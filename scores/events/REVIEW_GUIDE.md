# 怎样复核演出和恢复日历下载

每周任务的 Actions 摘要和新建的更新 PR 都有一份复核清单。运行产物也会保存同一份清单，保留 21 天。需要长期记录的原公告证据可单独归档。

## 先看近期要开演的条目

- **即将过期**的条目目前仍可下载。清单列出下一次周更之前会超出核对期限，而且届时还有场次未开演的节目。
- **已超过 14 天未成功复核**的条目需要重新打开公告。例如 11 月 30 日核实的节目，到 12 月 14 日当天仍有效，12 月 15 日北京时间零点起需要再次核对。
- **来源有变化或读取失败**的条目也需要核对。每台演出只列尚未开场、且受核对状态影响的场次。

## 打开原公告，逐场核对

1. 查看完整日期、开演时间、城市、场馆、演出团体及页面已收录的曲目。遇到同名巡演，请核对本城这一场；如果同一页列了多台节目，请按清单的 `sourceEntry` 找到对应节目。
2. 查看公告中是否有改期、延期或取消。公告已撤回、首页与正文冲突或需要登录时，保留原记录和待核对状态，直到取得新的确认。公告没有给出结束时间的场次，只记录开场时间。
3. 核实后在 `scores/events/data.json` 更新对应条目。保留 `id`、`sourceId` 与 `firstVerifiedAt`，将 `verifiedAt`、`lastAttemptAt` 和数据的 `lastRefreshAttemptAt` 按实际完成的核对填写。核对通过的条目使用 `source-verified`。售票公告保留 `ticketing`，按剧院或主办方公告核实的条目使用对应来源。
4. 保留原公告链接、实际核对时刻、读取方式、查到的事实与改动。取得原始网页或海报文件时，用原始字节计算 SHA-256。用浏览器看到公告但确实没有原始文件时，可按现有 `official-page-manual` 方式记录读到的内容；带 `sourceEntry` 的共享公告和海报继续按各自的文件校验要求处理。
5. 对改期的场次，按 [场次修订说明](README.md#refresh-and-review) 使用 `sessionRevisions`，保留原 UID 并提高 `sequence`。确认取消时，逐场检查页面和导出的处理。

通过构建、检查和正式发布后，已核对且还未开场的场次会恢复下载。读者若想自动接收后续改期，可以订阅日历；此前下载的独立 `.ics` 文件需要重新导入。

## 本地检查

```sh
python scripts/performance_calendar_review.py
python scripts/performance_calendar.py
python scripts/test-performance-calendar.py
python scripts/test-performance-calendar-review.py
python scripts/performance_calendar.py --build
node scripts/test-performance-calendar.mjs
```

默认检查接下来 7 天。可用 `--lookahead-days` 设为 1–31 天。`--as-of 2026-12-14T09:20:00+08:00` 用于查看当时会列出哪些条目。可以用 `--json` 和 `--markdown` 把报告保存成文件，命令保留原数据。

发布后查看演出条目的核对日期、原公告链接、单场下载和筛选下载。遇到改期，检查日历条目的 UID 与序列是否对应。
