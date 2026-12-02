# 久梦内部参考：GitHub 托管的加密阅读器

入口为 `/scores/library/jiumeng/`。访问入口、目录解密、PDF 预览与下载均在 GitHub Pages 页面内完成；文件密文来自本仓库四个专用 GitHub Releases。访客流程不调用原 Sites 服务，也不要求 ChatGPT 账户。

## 保护方式

这是公开托管密文、由持有密码的人在浏览器内解密的结构。它不提供服务器端账户鉴权、密码尝试限流或即时撤销权限。站点维护者不得把它描述为服务端私有文件存储或双因素身份认证。

- 目录 HTML、标题、BV、分块地址和每文件密钥一起存放在 `vault/catalog.enc.json` 的 AES-256-GCM 密文内。
- 目录密钥由现有模块访问密码通过 PBKDF2-SHA256（600,000 次、随机 16 字节盐）派生。AAD 为 `jiumeng-vault-v1:catalog`。
- 每个原 PDF 有独立随机 256 位文件密钥、128 位文件标识、64 位 nonce 前缀。原件按 8 MiB 分块，nonce 为前缀加大端 32 位块序号；认证数据同时绑定文件标识、序号、原件总长和块长。
- 外层解密后仍是原来已有密码的 PDF，内容字节及原 PDF 密码均不变。预览时 PDF.js 会另行询问原 PDF 密码。
- 密码、明文目录和文件密钥只留在当前页面内存。退出、离开页面或满 8 小时时清理会话；不写 localStorage、sessionStorage、IndexedDB 或 Cache API。8 小时是页面会话期限，不是对已知密码或已下载文件的撤销。
- 密码若泄露，必须按新的密钥和 nonce 重新加密、发布相关密文。仅换一个前端密码输入框不能撤销已取得的文件密钥；删除远端文件也不能撤销第三方已经保存的副本。

源 PDF Release `jiumeng-full-scores-20261202` 必须保持 draft。不要把原 PDF 或明文目录重新发布到公开仓库。

## 密文运输与预览

Release 附件不是常规 CORS 数据接口。每个附件仅包含固定回调包装的 Base64 密文，文件名采用随机文件标识，不含作品标题。

`chunk-transport.mjs` 使用 `sandbox="allow-scripts"` 的不透明来源 iframe，加载本站 `chunk-loader.html`。该 iframe 永远不接收密码、文件密钥、nonce 前缀或解密后的数据。它只加载固定仓库、固定四个标签的密文脚本，并将二进制密文传回父页。父页核对来源窗口、不透明来源、随机请求标识、文件和块标识、长度，再通过 AES-GCM 验证后提供 PDF 字节。iframe 的 CSP 禁止连接、表单、图片、嵌套窗口和其他执行入口。

整个页面最多同时加载两个密文块；每个 reader 仅缓存最近两个解密块。PDF.js 6.5.438 的 legacy 构建、worker、字体、CMap、ICC 和 WASM 均固定版本并自行托管。预览使用范围读取和单页 canvas，避免整份大谱同时渲染。

## 下载

`download.mjs` 使用独立 reader，并以增量 SHA-256 核对完整原 PDF。最后一个块会保留到摘要通过后才输出，防止浏览器仅凭 Content-Length 提前把未验证文件当成完整下载。

`download-sw.js` 只处理本模块下的一次性下载路径，不拦截其他网络请求，也不缓存文件。下载使用隐藏的同源 iframe 导航与响应附件头，避免 Chromium 对 `a[download]` 路径绕过 Service Worker 的问题。流程等待页面真正获得对应 worker 控制权，绑定发起页面和一次性随机 Token，支持取消、背压、超时清理与 worker 更新。

Service Worker 不可用时，只为不超过 64 MiB 的 PDF 使用校验后的 Blob 回退；更大文件会提示使用支持流式下载的浏览器，不会无上限地占用内存。

## 迁移与恢复

`migrate-jiumeng-vault.py` 从已认证的 GitHub draft Release 读取原 PDF，先逐份核对完整大小和 SHA-256，再加密上传。每次上传核对 GitHub 返回的附件名、状态、MIME、大小和摘要。每线程最多暂存一份原件，支持 1–4 个线程，并遵守 GitHub 的额度与重试等待。

默认使用 Python urllib。已有 httpx 时可加 `--transport httpx` 使用逐线程连接复用；它沿用相同的系统 HTTPS 代理和 CA，不自动跟随重定向或保存 Cookie。原件读取可并行，上传 POST 则逐个发送，实际开始时间至少相隔 1 秒。全部线程及重试共用每 60 秒最多 60 次上传尝试的预算，预算随加密 checkpoint 保存，恢复时不会清空；服务返回的额度与等待要求仍优先。

限流等待截止点也保存在加密 checkpoint 内，所有运行模式在恢复后的首次认证请求之前遵守它。没有明确等待头的持续限流使用有上限的指数退避；收到明确等待头时不缩短服务端要求。最后一次失败仍先保存冷却，明确的 403/429 不额外列举附件。只有上传结果可能不确定的失败才核对远端资产；重试耗尽时保留断点并退出，不能通过反复启动清空等待。

密钥和上传回执保存在**仓库外**的加密 checkpoint，AAD 为 `jiumeng-vault-v1:checkpoint`。checkpoint 必须备份；丢失它会丢失尚未写入最终目录的文件密钥。恢复时继续使用同一 checkpoint，禁止为同一文件标识随意更换密钥或 nonce。

配置只从 stdin 接收：`{"password":"<现有模块密码>","releases":[{"id":<实际ID>,"tag_name":"<实际标签>"},...]}`。应由隐藏输入或安全的进程内管道传入，禁止把密码放在 shell 参数、命令历史、公开日志或仓库文件内。GitHub token 由既有 `gh` 会话读取，仅保留在迁移进程内，且不会跟随下载重定向发送给 CDN。

迁移的固定清单为 719 个 PDF、25,590,449,454 原始字节、3,419 个块。四个目标标签为 `jiumeng-vault-20261202-01` 至 `04`，块数为 900 / 900 / 900 / 719。仅当新查询的远端附件清单全部核对通过，程序才生成正式 `catalog.enc.json`。

命令参数由 `python scripts/migrate-jiumeng-vault.py --help` 查看。`migrate` 可使用 `--ids` 或 `--limit` 小批执行；`verify` 只读复核并生成完整目录；`interop` 对真实已上传密文抽样，使用独立 Python 与 Node WebCrypto / 实际 `vault-crypto.mjs` 解密比较，不输出密钥或明文。

`generate-jiumeng-vault-reader.py` 生成的明文 BODY 必须写在公开仓库外；生成器会拒绝公开路径。分类与目录更改后，重新生成 BODY，再用完成的 checkpoint 执行 `verify` 产生新的加密目录。主站页面仍由 `npm run build:scores` 生成。

## 验证入口

```sh
python scripts/test-migrate-jiumeng-vault.py
node --test scripts/tests/test-jiumeng-vault-crypto.mjs scripts/tests/test-jiumeng-vault-download.mjs scripts/tests/test-jiumeng-vault-download-worker.mjs
python scripts/test-jiumeng-gate.py
npm run check:scores
```

发布前还需在实际浏览器验证首次进入、原 PDF 密码提示、翻页、缩放和下载交接。合成测试只能使用公开的虚构数据，不能把真实目录密码或文件密钥写入演示页面。最终清理临时兼容性页面和测试附件。
