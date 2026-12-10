#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys
import unittest
sys.dont_write_bytecode = True
from score_section_search import catalogue_sections, number_value, part_section_aliases

ROOT = Path(os.environ.get('SCORE_TEST_ROOT', Path(__file__).resolve().parents[1]))


def parts(*names):
    return [{'filename': name, 'pages': 2} for name in names]


class SectionSearchTest(unittest.TestCase):
    def test_number_spellings_and_invalid_sequences(self):
        for text, expected in [('１', 1), ('01', 1), ('一', 1), ('十', 10), ('一十', 10),
                               ('十一', 11), ('二十', 20), ('二十一', 21), ('一百零一', 101),
                               ('一〇', 10), ('两', 2), ('Ⅰ', 1), ('Ⅹ', 10), ('XI', 11)]:
            with self.subTest(text=text): self.assertEqual(number_value(text), expected)
        for text in ['0', '一百一', 'v13', 'iviv', '2026', 'M1', '1-10', '1.0']:
            with self.subTest(text=text): self.assertIsNone(number_value(text))

    def test_qicai_number_and_named_directory_agree(self):
        work = {'slug': 'qicai-zhihe', 'movements': ['绿·风之歌', '蓝·水之歌']}
        names = ['0001_01·绿·风之歌｜01_筝独奏.pdf', '0067_02·蓝·水之歌｜01_筝独奏.pdf',
                 '0001_02·绿·风之歌｜01_筝独奏.pdf', '0001_全曲｜01_筝独奏.pdf',
                 '0001_v01_绿·风之歌_筝独奏.pdf', '0001_筝独奏_绿·风之歌.pdf']
        self.assertEqual(part_section_aliases(work, parts(*names)),
                         {names[0]: '第1乐章', names[1]: '第2乐章'})

    def test_hongloumeng_is_piece_not_movement(self):
        work = {'slug': 'hongloumeng-zuqu', 'movements': ['01 序曲', '10 叹香菱', '11 聪明累']}
        names = ['笛子_固定调_01_序曲.pdf', '笛子_固定调_10_叹香菱.pdf',
                 '笛子_固定调_11_聪明累.pdf', '笛子_固定调_01_叹香菱.pdf', '笛子_整体.pdf',
                 '2026_12_01_序曲.pdf', '2026_01_序曲.pdf']
        self.assertEqual(part_section_aliases(work, parts(*names)),
                         {names[0]: '第1曲', names[1]: '第10曲', names[2]: '第11曲'})

    def test_existing_explicit_directory_is_reused_without_slug_rule(self):
        work = {'slug': 'fixture-suite', 'movements': ['引子', '第一乐章：清晨（40小节）', '第十乐章 夜曲']}
        names = ['M1_清晨_P1_梆笛.pdf', 'M10_夜曲_P1_梆笛.pdf', '0001_引子_P1_梆笛.pdf',
                 'P1_梆笛.pdf', '2026_12_01_P1_清晨.pdf', 'M2_清晨_P1_梆笛.pdf']
        self.assertEqual(part_section_aliases(work, parts(*names)),
                         {names[0]: '第1乐章', names[1]: '第10乐章'})

    def test_whole_score_and_multi_section_labels_are_not_inferred(self):
        work = {'slug': 'fixture-suite', 'movements': ['第一乐章 清晨', '第二乐章 夜曲']}
        names = ['全曲_M1_清晨_P1.pdf', '0001_00_整曲｜M1_清晨_P1.pdf',
                 '整体_M2_夜曲_P1.pdf', 'M1_清晨_M2_夜曲_P1.pdf']
        self.assertEqual(part_section_aliases(work, parts(*names)), {})

    def test_untyped_directory_bars_versions_and_serials_do_not_create_movements(self):
        for labels in [['春', '夏', '秋', '冬'], ['01 清晨', '10 夜曲'], ['Ⅰ 清晨', 'Ⅱ 夜曲'],
                       ['全曲（单乐章，第1—10小节）'], ['排练分段一（第1—10小节）']]:
            with self.subTest(labels=labels):
                work = {'slug': 'untyped', 'movements': labels}
                self.assertEqual(catalogue_sections(work), [])
                self.assertEqual(part_section_aliases(work, parts('0001_01_梆笛.pdf', '2026_01_清晨.pdf')), {})

    def test_source_objects_are_not_mutated(self):
        work = {'slug': 'qicai-zhihe', 'movements': ['绿·风之歌']}
        files = parts('0001_01·绿·风之歌｜01_筝独奏.pdf')
        before = json.dumps([work, files], ensure_ascii=False)
        part_section_aliases(work, files)
        self.assertEqual(json.dumps([work, files], ensure_ascii=False), before)

    def test_current_catalogue_coverage_uses_real_names(self):
        works = json.loads((ROOT / 'scores/data/works.json').read_text(encoding='utf-8'))
        text = (ROOT / 'scores/parts-index.js').read_text(encoding='utf-8')
        all_parts = json.loads(text[text.index('{'):text.rfind('}') + 1])
        work = next(w for w in works if w['slug'] == 'qicai-zhihe')
        aliases = part_section_aliases(work, all_parts[work['slug']])
        self.assertEqual(len(aliases), 924)
        self.assertEqual(set(aliases.values()), {f'第{n}乐章' for n in range(1, 8)})
        work = next(w for w in works if w['slug'] == 'hongloumeng-zuqu')
        aliases = part_section_aliases(work, all_parts[work['slug']])
        self.assertEqual(set(aliases.values()), {f'第{n}曲' for n in range(1, 16)})
        self.assertTrue(all('整体' not in name for name in aliases))


if __name__ == '__main__': unittest.main()
