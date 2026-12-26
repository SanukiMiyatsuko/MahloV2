import MahloV2.WF.Wmax
import MahloV2.SideMushroom.Stack

/-! 新しい ocf-mahlo の基本列（項の構造から直接計算する形）。

項のノルム `nm` と、`u` 未満の項を下から近似する関数 `ap k E u` を定める。`E` は崩壊の条件 `z ∈ C(g, d)` の列で、
`r = ap k E u` は、条件を満たす `u` 未満の標準形の中で次の二つを満たす。

* `r` より大きい `z` のノルムは `k` 以上
* `r` より大きい `z` のノルムは `r` のノルム以上

基本列 `a[n]` の共終性とバッハマン性は、この二つだけから出る（`Main.lean`）。 -/

namespace MahloOCF.FS

open Tm

/-- ノルム -/
def nm : Tm → Nat
  | .zero => 0
  | .M _ => 1
  | .plus a b => max (nm a) (nm b + 1)
  | .Om c => nm c + 1
  | .Xi _ a => nm a + 1
  | .Psi π a => max (nm π + (isXi π).toNat) (nm a + 1)

/-! ### 和 -/

/-- `a + r`（`a` は和でなく、`r` の加数は `a` 以下） -/
def pl (a r : Tm) : Tm := if r = .zero then a else .plus a r

/-- `p` を `n + 1` 個並べた和 -/
def rep (p : Tm) : Nat → Tm
  | 0 => p
  | n + 1 => .plus p (rep p n)

/-- 順序数の和 `r + w`（`w` は和でない項） -/
def ad (w : Tm) : Tm → Tm
  | .zero => w
  | .plus a b => if Lt a w then w else .plus a (ad w b)
  | r => if Lt r w then w else .plus r w

/-- `u` の最後の加数の下を `p` で近似したときの、`u` の下の近似。ノルムが `k` に届くまで `p` を並べる -/
def asm (k : Nat) : Tm → Tm → Tm
  | .zero, _ => .zero
  | .plus a b, p => pl a (asm k b p)
  | _, p => if p = .zero then .zero else rep p (k - nm p)

/-! ### `par` をさかのぼる -/

/-- `f`、`par f`、… のうち条件 `p` を満たす最初のもの（なければ `0`） -/
def up (p : Tm → Bool) (f : Tm) : Tm :=
  if _h : nb f then if p f then f else up p (par f) else .zero
termination_by f.size
decreasing_by exact size_par _h

def isPsi (π : Tm) : Tm → Bool
  | .Psi σ _ => σ == π
  | _ => false

def arg : Tm → Tm
  | .Psi _ a => a
  | _ => .zero

/-- 階が `j` で、`Ξ_j` の引数が `b` 以上 -/
def ge (j : Nat) (b f : Tm) : Bool := lev f == j && (en f).t == 2 && !decide (Lt (en f).d b)

/-- `Ξ(D)` を作るときに、`D` の中に `w` 以上のものが見えること -/
def sees (w D : Tm) : Bool := !decide (Lt (par (.Xi (lev w) D)) w)

/-- `b` の末尾から `w` 以下の加数を落とす。手前の加数に `w` が見えるなら落とさない -/
def cut (w : Tm) : Tm → Tm
  | .zero => .zero
  | .plus a b => if sees w a then .plus a b else
      if cut w b = .zero then if Lt w a then a else .zero else .plus a (cut w b)
  | b => if Lt w b then b else .zero

/-! ### 近似 -/

/-- `Ω` を `n + 1` 回かぶせる -/
def tow (s : Tm) : Nat → Tm
  | 0 => .Om s
  | n + 1 => .Om (tow s n)

/-- `v` のすぐ上の `Ω` の塔 -/
def tower (k : Nat) (v : Tm) : Tm :=
  if k ≤ nm v then v else
    let s := if v = .zero then .zero else .plus v one
    tow s (k - 1 - nm s)

section
variable (A : List (Tm × Tm) → Tm → Tm) (k j : Nat)

/-- `w` から上の、`Ξ_j(y)`（`y < b` で `y` に `w` が見えるもの）で作られる範囲の近似 -/
def bel (E : List (Tm × Tm)) (u : Tm) : Nat → Tm → Tm → Tm
  | 0, w, _ => w
  | n + 1, w, b =>
    if k ≤ nm w then w else
    if cut w b = .zero then tower k (if w = .zero then kTerm (j - 1) else w) else
    let y := A ((cut w b, u) :: E) (cut w b)
    let y := if sees w y then y else ad w y
    bel E u n (.Xi j y) y

/-- `Ξ_j(B)` の下の近似 -/
def xi (B : Tm) : List (Tm × Tm) → Tm
  | [] => .zero
  | (g, d) :: E =>
    let u := .Xi j B
    let w := up (isPsi u) (par d)
    if w ≠ .zero ∧ ¬ Lt (arg w) g then bel A k j ((g, d) :: E) u k w B else
    if Lt (succT B) g then
      let x := A ((g, d) :: E) g
      bel A k j ((g, d) :: E) u k (.Psi u (if Lt B x then x else succT B)) B
    else bel A k j ((g, d) :: E) u k (up (ge j B) (par u)) B

/-- `u` より小さい `d` の条件だけを残す -/
def filt (u : Tm) : List (Tm × Tm) → List (Tm × Tm)
  | [] => []
  | e :: E => if Lt e.2 u then e :: E else filt u E

/-- `Ω_c`（`c` は `0` か後続）の下の近似 -/
def om (c : Tm) : List (Tm × Tm) → Tm
  | [] => .zero
  | (g, d) :: E => if g = .zero then if c = .zero then .zero else omOf (predT c) else .Psi (.Om c) (A ((g, d) :: E) g)

/-- `M_j` の下の近似 -/
def mah : List (Tm × Tm) → Tm
  | [] => .zero
  | (g, .Xi i D) :: E => if i = j then xi A k j D E else bel A k j ((g, .Xi i D) :: E) (.M j) k .zero g
  | (g, d) :: E => bel A k j ((g, d) :: E) (.M j) k (up (ge j g) d) g

/-- 和でない `u` の下の、和でない項の近似（`u` が和なら最後の加数の下） -/
def low : Tm → List (Tm × Tm) → Tm
  | .zero, _ => .zero
  | .plus _ b, E => low b E
  | .Psi π B, E => low π ((B, .Psi π B) :: filt (.Psi π B) E)
  | .Xi j B, E => xi A k j B (filt (.Xi j B) E)
  | .Om c, E => if isRegTerm (.Om c) then om A c (filt (.Om c) E) else omOf (asm k c (low c E))
  | .M j, E => mah A k j (filt (.M j) E)

end

/-- `u` 未満で条件 `E` を満たす項の近似 -/
def ap : Nat → List (Tm × Tm) → Tm → Tm
  | 0, _, _ => .zero
  | k + 1, E, u => asm (k + 1) u (low (ap k) (k + 1) u E)

/-- 基本列 `a[n]`。ノルムの下限 `k` を一つずつ上げた近似のうち、それまでで最大のもの -/
def fs (a : Tm) : Nat → Tm
  | 0 => ap (nm a + 1) [] a
  | n + 1 => let r := ap (nm a + n + 2) [] a; let s := fs a n; if Lt s r then r else s

end MahloOCF.FS
