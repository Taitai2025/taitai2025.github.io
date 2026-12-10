"""Search-only section aliases from an edition's existing directory and filenames.

Nothing here changes filenames, file order, release keys, pages or access state.
A serial number, a voice number, a version number or a bar range is not a section.
"""
import re
import unicodedata

# These two supplied editions have explicit, separately verified section kinds.
# Other editions need a literal ordinal unit in their existing directory labels.
CATALOGUE_KINDS = {'qicai-zhihe': '乐章', 'hongloumeng-zuqu': '曲'}
NUMBER = r'(?:[0-9]+|[零〇一二两三四五六七八九十百]+|[ivxlcdm]+)'
ORDINAL = re.compile(rf'^第\s*({NUMBER})\s*(乐章|分曲|曲|段)\s*[：:·._ -]*(.*)$')


def number_value(value):
    value = unicodedata.normalize('NFKC', value).lower().replace('两', '二').replace('〇', '零')
    value = re.sub(r'\s+', '', value)
    if value.isascii() and value.isdigit():
        number = int(value)
    elif re.fullmatch(r'[ivxlcdm]+', value):
        roman = {'i': 1, 'v': 5, 'x': 10, 'l': 50, 'c': 100, 'd': 500, 'm': 1000}
        number = sum(-roman[c] if i + 1 < len(value) and roman[c] < roman[value[i + 1]] else roman[c]
                     for i, c in enumerate(value))
        remainder, canonical = number, ''
        for size, label in ((1000, 'm'), (900, 'cm'), (500, 'd'), (400, 'cd'), (100, 'c'),
                            (90, 'xc'), (50, 'l'), (40, 'xl'), (10, 'x'), (9, 'ix'), (5, 'v'), (4, 'iv'), (1, 'i')):
            while remainder >= size:
                canonical += label
                remainder -= size
        if value != canonical:
            return None
    elif re.fullmatch(r'[零一二三四五六七八九]+', value):
        number = int(''.join(str('零一二三四五六七八九'.index(c)) for c in value))
    elif re.fullmatch(r'(?:[一二三四五六七八九]百(?:零[一二三四五六七八九]|[一二三四五六七八九]十[一二三四五六七八九]?)?|[一二三四五六七八九]?十[一二三四五六七八九]?)', value):
        number, digit = 0, 0
        for char in value:
            if char in '十百':
                number += (digit or 1) * {'十': 10, '百': 100}[char]
                digit = 0
            else:
                digit = '零一二三四五六七八九'.index(char)
        number += digit
    else:
        return None
    return number if 1 <= number <= 999 else None


def clean(value):
    return unicodedata.normalize('NFKC', value).lower().strip()


def title_key(value):
    return re.sub(r'[\s·•・]', '', value)


def catalogue_sections(work):
    kind = CATALOGUE_KINDS.get(work.get('slug'))
    sections = []
    for position, raw in enumerate(work.get('movements', []), 1):
        label = re.split(r'[（(]', clean(raw), maxsplit=1)[0].strip()
        if label.startswith(('全曲', '整曲', '整体', '排练分段')):
            continue
        match = ORDINAL.fullmatch(label)
        if match:
            number, unit, title = number_value(match[1]), match[2], match[3]
        elif kind == '乐章':
            # The named seven-movement catalogue supplies the order, not file serials.
            number, unit, title = position, kind, label
        elif kind == '曲':
            match = re.fullmatch(rf'({NUMBER})[\s·._-]+(.+)', label)
            if not match:
                continue
            number, unit, title = number_value(match[1]), kind, match[2]
        else:
            continue
        if number and title:
            sections.append((number, '曲' if unit == '分曲' else unit, title_key(title)))
    return sections


def part_section_aliases(work, parts):
    sections = catalogue_sections(work)
    if not sections:
        return {}
    result = {}
    for part in parts:
        filename = part['filename']
        # Date components can resemble a section number followed by its title.
        if re.search(r'(?:^|[_\s])(?:19|20)[0-9]{2}[-_./](?:0?[1-9]|1[0-2])(?:[-_./]|$)', clean(filename)):
            continue
        # Delimited directory labels are considered as labels. No loose numeric scan.
        fields = re.split(r'[_｜|]', re.sub(r'\.pdf$', '', clean(filename)))
        if any(re.fullmatch(r'(?:[0-9]+[·. -]*)?(?:全曲|整曲|整体|全套)(?:.*)', field.strip()) for field in fields):
            continue
        found = set()
        for number, unit, title in sections:
            for index, field in enumerate(fields):
                # A directory label can combine its number and title in one field.
                match = re.fullmatch(rf'({NUMBER})[\s·. -]+(.+)', field.strip())
                if match and number_value(match[1]) == number and title_key(match[2]) == title:
                    found.add(f'第{number}{unit}')
                # Or the existing filename can separate the directory number/title.
                if index and title_key(field) == title:
                    previous = fields[index - 1].strip()
                    if previous.startswith('m') and previous[1:].isdigit():
                        previous = previous[1:]
                    if number_value(previous) == number:
                        found.add(f'第{number}{unit}')
        if len(found) == 1:
            result[filename] = found.pop()
    return result
