# Official performance calendar

Public route: `/scores/events/`. The shared site builder calls `performance_calendar.build(api)`.

`sources.json` is the explicit allowlist. `data.json` is the committed factual snapshot. The builder produces `index.html`, `calendar.json`, `calendar.ics` and `ics/event-*.ics`. It uses the snapshot's `lastRefreshAttemptAt` date, not the build machine's current date, so an unrelated build on another day is deterministic. The browser uses current Beijing time to hide past sessions and mark verification older than 14 days.

## What is included

Curated public announcements for professional Chinese orchestras, major Chinese instrumental concerts and selected institution-led/crossover productions. Concerts outside mainland cities are identified by city; overseas tours are excluded. It is a selected national directory, not a claim to exhaustive city or ticket coverage. Multi-session productions stay in one record; each session gets its own stable iCal UID. Unknown end times, ticket availability and sales status are never inferred.

The initial metadata was checked on 2026-11-30 against the official pages. A private Beijing reading Page supplied leads only; its text, URL and private context are not reproduced publicly. The initial official raw responses and SHA audit are retained outside the repository in the local project build folder. The public data keeps the primary URLs, factual dates, source hashes and independent classification, with no copied posters or full promotional text.

## Refresh and review

The weekly workflow is `.github/workflows/performance-calendar.yml`, Monday at 01:20 UTC / 09:20 Beijing time. `workflow_dispatch` supports a manual run. GitHub can delay schedules, and schedules in forks may need to be enabled by the repository owner. A workflow file alone does not prove an active schedule; check the repository Actions page after merging.

The job reads only the configured public HTTPS hosts, one listing page and capped detail links. It checks robots rules, respects short crawl delays, accepts robots 404/410 as no declared file, and defers 401/403, inaccessible policies, login/captcha or unexpected templates. There is no browser automation, authentication, calendar-account access or general web crawl. It does not disable TLS validation. Each response is capped at 2 MB, the whole job at 80 HTTP requests, and redirects cannot leave the exact official host.

New records require a supported template with unambiguous official title, full Gregorian date, time and domestic venue. A 200 response alone is insufficient. A failed parse or source read preserves the last successful `verifiedAt` and facts, marks the retained record `needs-review`, and records a reason. Manual-only official social posts retain their last human verification date and are not represented as automatically refreshed. A changed cancellation/postponement headline is deferred for human review.

The workflow rebuilds only calendar outputs, runs offline checks, and uploads a 21-day report artifact. It creates a unique `calendar-refresh-<run-id>-<attempt>` branch and pull request using only `contents: write` and `pull-requests: write`. It does not force-push, overwrite an existing branch, merge automatically, post announcements or write main. If an earlier calendar PR is still open, it retains the new report/artifact and leaves that branch untouched. Review/merge or close the earlier PR before the next proposed publication. If GitHub disallows PR creation, the failed step and artifact provide the reviewable data; the workflow does not change repository settings.

When the verified start moves within the same day for a one-session concert and the original time is still in the future, the iCal export retains the original UID and increments the sequence. When schedule changes cannot be paired confidently, the weekly report lists both the approved and newly observed times and keeps the previously verified event for review. After confirming a rescheduling, an editor can set sessionRevisions for the affected current start. Each entry uses uidStart for the original published local start and sequence for its next positive revision number. Keep one mapping per affected session and retain the source evidence for the change. [iCalendar UID and sequence](https://www.rfc-editor.org/rfc/rfc5545.html#section-3.8.4.7)

After review, merge the PR through the normal repository process. That merge is the publication decision. Source failures and manual-only items deserve attention before merge. Adding a source requires a reviewed allowlist/parser change; do not add broad feeds or infer times from search snippets.

## Local commands

```sh
python scripts/performance_calendar.py                 # offline validation only
python scripts/test-performance-calendar.py            # parser/freshness/ICS/determinism checks
python scripts/performance_calendar.py --build          # calendar-only deterministic build
node scripts/test-performance-calendar.mjs              # filters and ICS export; npm install required
python scripts/performance_calendar.py --refresh --report /tmp/calendar-refresh-report.json
```

`--refresh` is the only network-enabled mode. Full site rebuild remains `npm run build:scores`. Calendar data is a static snapshot. Downloaded iCal files are one-time copies rather than subscriptions; users should open the official page before travelling or buying tickets.
