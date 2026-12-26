# ocf-mahlo の新しい版（MahloV2）

## 定義
項と比較は元の ocf-mahlo のまま。標準形の条件のうち、`Ξ_n(a)` の `a ≤ M_n⁺` だけを外した。
`Ξ_n(a)` の条件は「`n ≥ 1`、`a` が標準形、`a ∈ C(a, M_n)`」になる（`lean/MahloV2/Notation.lean` の `isNF`）。
`Ξ_1(M_2)` のように、上の Mahlo 基数を下の Mahlo 基数への崩壊の引数に使えるようになる。
元の標準形はすべて標準形のままで、順序も変わらない。

## 構成（`lean/`、Lean v4.36.0、`lake build`）
- **記法系**（公理は `propext`・`Quot.sound` だけ）: `MahloV2/Notation.lean` と `MahloV2/WF/`。
  意味論のファイルは読み込まない。
- **SideMushroom との比較**（公理は `propext`・`Quot.sound` だけ）: `MahloV2/SideMushroom/`。記法系を読み込む。
  `WellFounded.lean`・`isNF.lean`・`isOT.lean` は BuchholzsPsi の SideMushroom の写し（import の行だけ変更、MIT、同じフォルダの `LICENSE`）。
- **基本列**（公理は `propext`・`Quot.sound` だけ）: `MahloV2/FS/`。記法系と、`SideMushroom/` の `Stack.lean`・`Abs.lean`・`Main.lean` を読み込む。
- **意味論**（`Classical.choice` を使ってよい側）: `MahloV2/Semantics/`。記法系を読み込む。逆向きの読み込みは無い。

## 記法系の定理（`MahloV2/WF/`、仮定なし）
| 定理 | 場所 | 内容 |
|---|---|---|
| `wellFounded_NFLt` | `Main.lean` | **標準形の上の `<` は整礎** |
| `lt_strictTotal_NF`・`cmp_eq_iff_NF`・`cmp_swap_NF` | `Main.lean` | 標準形の上の `<` は狭義全順序で、`cmp` と合う |
| `fs_psi_succ_NF` | `Main.lean`（証明は `Fund.lean`） | `π = Ω_0`・`Ω_{c+1}` のとき `Ψ_π(b+1)` は `Ψ_π(b)·(n+1)` の上限 |
| `coll_wmax`・`wmax_of_WNF` | `Wmax.lean` | `Wmax` の元の崩壊は `Wmax` に入り、標準形はすべて `Wmax` に入る |

整礎性は最大区別集合 `Wmax` の方法。元の `Wmax.lean` の前半（`M_n ∈ Wmax` まで）はほぼそのままで、後半を組み直した。
元は `M_n⁺` 以下の範囲 `WK n` の整礎性を先に示していたが、ここでは引数に上限が無いので、`a ∈ Wmax` についての帰納法で
「`a` を引数とする崩壊はすべて `Wmax` に入る」（`coll_wmax`）を直接示す。

## 基本列（`MahloV2/FS/`、仮定なし）
可算な標準形 `a` の基本列 `a[n]`（`fs a n`、定義は `Defs.lean`）。項の構造から直接計算し、候補の全列挙はしない。

| 定理 | 場所 | 内容 |
|---|---|---|
| `MahloNF.isFS` | `Main.lean` | 降下（`a[n] < a`）、単調性、共終性、バッハマン性（`a[n] < b < a` なら `a[n] ≤ b[0]`） |
| `fs_cof` | `Main.lean` | 共終性の具体的な形: `b < a` なら `b ≤ a[nm b]` |
| `ap_spec` | `Main.lean` | 近似 `ap k E u` の仕様。下の二つの不等式 |

- 考え方: 近似 `r = ap k [] a` は、`r < b < a` となるどの標準形 `b` についても `k ≤ nm b` と `nm r ≤ nm b` を満たす。
  上の性質はこの二つだけから出る。`r` は「ノルムが `k` 未満で最大の項」とは限らないので、`a[n]` の値は
  `Norm.lean` のノルムの基本列とは一致しない。
- ノルム `nm` は `Norm.lean` の `nmM` とは別のもの:
  `nm 0 = 0`、`nm M_n = 1`、`nm (a+b) = max (nm a) (nm b + 1)`、`nm Ω_c = nm c + 1`、`nm Ξ_n(a) = nm a + 1`、
  `nm Ψ_π(a) = max (nm π) (nm a + 1)`（`π` が `Ξ` のときは `nm π + 1`）。同じノルムの項は有限個とは限らない。
- `a[n]` は `k = nm a + 1, …, nm a + n + 1` の近似のうち最大のもの。近似の計算を `n + 1` 回行う。
- 計算量: 近似 1 回の再帰の回数は、乱択 1 万 8 千項で `a[0]` が最大 33 回、`k` を 20 増やしても最大 106 回。
  `Ω` を深く重ねた項では大きさのおよそ二乗で増え、大きさ 40 で約 1,600 回（見つかった中で最悪の例。上限の証明ではない）。
  コンパイルした Lean では `a[0]` から `a[3]` までが平均 0.1 ミリ秒未満、最大 0.1 秒ほど。
  深い入れ子では項の比較 `cmp` 自体が重くなり、そこが計算時間を決める。

## SideMushroom との比較の定理（`MahloV2/SideMushroom/`、仮定なし）
`MahloNF` はこの版の可算な（`Ω_0` 未満の）標準形全体、`MushNF` は SideMushroom の可算な標準形（`isOT`）全体。

| 定理 | 場所 | 内容 |
|---|---|---|
| `toMushNF`・`toMushNF_lt` | `Main.lean`（証明は `Stack.lean`・`OfMahlo.lean`） | `MahloNF` から `MushNF` への埋め込み（狭義単調な写像） |
| `ofMushNF`・`ofMushNF_lt` | `Main.lean`（証明は `ToMahlo.lean`） | `MushNF` から `MahloNF` への埋め込み |
| `sameHeight` | `Main.lean`（証明は `Abs.lean`） | 順序を保つ対応 `R` で、どちらの側のどの元にも相手がないことはない（`¬¬ ∃`）ものがある |
| `Nm.isFS`・`MahloNF.nm`・`MushNF.nm` | `Abs.lean`・`Norm.lean` | ノルムの基本列 `a[n] = max{ b < a : N b ≤ N a + n }` は単調・共終で、バッハマン性を満たす（二つの体系とも） |
| `tightIso`・`mahloIso` | `Iso.lean`（証明は `Abs.lean` の `Tight.iso`） | 順序同型の仮組み。`h a` が `h (a[n])` のどれよりも大きい最小の元になる写像 `h`（`Tight`）があれば、順序同型ができて、逆写像も計算できる |
| `sizeIso` | `Iso.lean`（証明は `Abs.lean` の `candIso`） | 仮定を弱めた仮組み。同じ位置にある相手の大きさを、両側とも計算できる関数で押さえられれば、順序同型ができる。相手の候補が有限個になり、どれが相手かは順に決められる |

次の三つは別のことで、証明したのは 1 と、2 の二重否定つきの形。
1. **両向きの埋め込み**: 上の `toMushNF` と `ofMushNF`。互いに逆写像ではない。
2. **順序型の一致**: 排中律を使えば、整列順序どうしの両向きの埋め込みから出る。排中律なしでは `sameHeight` の形になる。
3. **順序同型**（逆写像を持つ、計算できる写像）: 仮組みだけ。残っている仮定は、`Tight` を満たす `h` があることか、
   `sizeIso` の見積もり（`p` と `q`）があることの、どちらか一方。
   `toMushNF` は像に隙間があるので `h` には使えない。基本列の側は `FS` の性質だけを使うので、別の基本列に取り替えてよい。
   `mahloIso` は `FS/` の基本列を使った形。

## 意味論の定理（`MahloV2/Semantics/`）
| 定理 | 場所 | 内容 |
|---|---|---|
| `isNF_iff_good` | `NF.lean` | 計算できる `isNF` は意味論の標準形の判定とちょうど一致 |
| `nfValue_iff_C` | `Complete.lean` | 標準形の値の集合はちょうど `C(Λ, 0)` |
| `wellFounded_lt`・`lt_strictTotal` | `Complete.lean` | 弱 Mahlo 基数の列を仮定した整礎性と全順序 |
| `index_form`・`Coll_eq_Psi`・`Coll_Psi`・`Coll_K_eq` | `Index.lean` | `Ψ` の添字を任意の順序数に広げても値は増えない |
| `cmp_ordVal`・`ordVal_range`・`ordVal_fs` | `Unconditional.lean` | 仮定なしの値 `ordVal`（始切片の順序型）。この 3 つは `Classical.choice` なし |
| `closure_iso_orderType` | `Agree.lean` | `C(Λ, 0)` と `ordVal` の値は順序を保って一対一に対応 |
| `ordVal_xi_xi`・`Xi_mem_C_iff` ほか | `Design.lean` | 比較の規則の仮定なしの形、最小元の原理が排中律を導くこと、Rathjen 型の条件との対応 |

`Index.lean` では、今の閉包 `C` の上で、添字の形にも底にも制限を付けない崩壊 `Coll_π(b)` を考える。
- 値が `π` より小さくなる添字は `Ω_0`・`Ω_{ζ+1}`・`Ξ_m(δ)`・`M_m` だけ（`index_form`）。
- `M_m` 以外では今の `Ψ_π(b)` と一致し（`Coll_eq_Psi`）、`Ψ` の値を添字にすると崩れない（`Coll_Psi`）。
- `M_m` では `Ψ_{Ξ_m(b)}(b+1)` と一致する（`Coll_K_eq`、`b` は正規）。

閉包 `C` の側にも `Coll` を足して作り直した体系については、証明していない。

元の `Unconditional.lean` のうち、記法系だけで言える定理は `WF/Main.lean` に移した。元の `Design.lean` と違うのは、
`Ξ` の引数の上限についての仮定が要らなくなったことだけ。

## 証明していないこと
- SideMushroom との順序同型（両向きの埋め込みはある）。
- `FS/` の近似が `k` について単調なこと（検査では崩れなし）。証明していないので、`a[n]` はそれまでの最大を取る形にしてある。

## 数値検査（`compare/`）
証明の前に写像の候補を C++ で書き、像が標準形になるか、順序を保つかを調べたもの。
- この版から SideMushroom へ: Lean の証明に使った写像は `emb3.h`。`emb.h`・`emb2.h` はその前の候補。
- SideMushroom からこの版へ: Lean の証明に使った写像は `inv2.h`。`inv.h` はその前の候補。

使い方（`g++ -O2 -std=c++17`）:
- `g1 大きさ Mの数`・`g2 個数 Mの数 種 大きさ上限`: `emb3.h` の全列挙と乱択。`t1`・`t2` は `emb.h` の同じ検査。
- `y1 大きさ 添字の上限`・`y2 個数 添字の上限 種 大きさ上限`: `inv2.h` の全列挙と乱択。`u1`・`u2` は `inv.h` の同じ検査。
- `t0` は Lean の定義との突き合わせ用、`t3` は途中の値を見るためのもの。
