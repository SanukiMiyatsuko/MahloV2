import MahloV2.SideMushroom.Main

/-! 二つの体系のノルムと、そこから作る基本列（`Nm.fs`）。

`a[n]` は「ノルムが `N a + n` 以下で `a` より小さい標準形」のうち最大のもの。候補を全部並べて選ぶので計算量は大きく、
使うのは性質（`Nm.isFS`）だけ。 -/

namespace SideMushroom

open MahloOCF (Tm Lt WNF)

/-! ## 新しい ocf-mahlo -/

/-- 項のノルム。`Ψ` の添字の `Ω_c` は `c` だけを数えるので、`N 1 = 1` になる -/
def nmM : Tm → Nat
  | .zero => 0
  | .plus a b => nmM a + nmM b
  | .M n => n
  | .Om c => nmM c + 1
  | .Xi n a => n + nmM a
  | .Psi (.Om c) a => nmM c + nmM a + 1
  | .Psi π a => nmM π + nmM a + 1

/-- ノルムが `k` 以下の標準形をすべて含む一覧 -/
def enM : Nat → List Tm
  | 0 => [.zero]
  | k + 1 =>
    let l := enM k
    .zero :: (List.range (k + 2)).flatMap (fun n => .M n :: l.map (.Xi n)) ++ l.map .Om ++
      l.flatMap fun a => l.flatMap fun b => [.plus a b, .Psi a b, .Psi (.Om a) b]

theorem nmM_pos {x : Tm} (hx : WNF x) (h : x ≠ .zero) : 1 ≤ nmM x := by
  induction x with
  | zero => exact absurd rfl h
  | M n => exact hx.M
  | plus a b iha _ => exact Nat.le_trans (iha hx.plus.1 (by rintro rfl; cases hx.plus.2.2.1)) (Nat.le_add_right _ _)
  | Om c => exact Nat.le_add_left _ _
  | Xi n a => exact Nat.le_trans hx.xi.1 (Nat.le_add_right _ _)
  | Psi π a => cases π <;> exact Nat.le_add_left _ _

theorem mem_enM : ∀ {x : Tm}, WNF x → ∀ {k}, nmM x ≤ k → x ∈ enM k := by
  have hz : ∀ k, Tm.zero ∈ enM k := fun k => by cases k <;> exact List.mem_cons_self
  intro x
  induction x using MahloOCF.size_induction with
  | h x ih =>
  intro hx k h
  by_cases h0 : x = .zero
  · exact h0 ▸ hz _
  have := nmM_pos hx h0
  obtain ⟨k, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have H {y : Tm} (h1 : y.size < x.size) (h2 : WNF y) (h3 : nmM y ≤ k) : y ∈ enM k := ih y h1 h2 h3
  simp only [enM, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  cases x with
  | zero => exact absurd rfl h0
  | M n =>
    simp only [nmM] at h
    exact .inl (.inl (.inr ⟨n, by omega, .inl rfl⟩))
  | plus a b =>
    simp only [nmM] at h
    simp only [Tm.size] at H
    have h1 := nmM_pos hx.plus.1 (by rintro rfl; cases hx.plus.2.2.1)
    have h2 := nmM_pos hx.plus.2.1 hx.plus.2.2.2
    exact .inr ⟨a, H (by omega) hx.plus.1 (by omega), b, H (by omega) hx.plus.2.1 (by omega), .inl rfl⟩
  | Om c => exact .inl (.inr ⟨c, H (Nat.lt_succ_self _) hx.om.1 (Nat.le_of_succ_le_succ h), rfl⟩)
  | Xi n a =>
    have h1 := hx.xi.1
    simp only [nmM] at h
    exact .inl (.inl (.inr ⟨n, by omega, .inr ⟨a, H (Nat.lt_succ_self _) hx.xi.2.1 (by omega), rfl⟩⟩))
  | Psi π a =>
    simp only [Tm.size] at H
    obtain rfl | ⟨c, rfl, _⟩ | ⟨n, d, rfl⟩ := hx.psi_shape <;> simp only [nmM] at h
    · exact .inr ⟨_, hz k, a, H (by omega) hx.psi.aF (by omega), .inr (.inr (.inl rfl))⟩
    · simp only [Tm.size] at H
      exact .inr ⟨c, H (by omega) hx.psi.piF.om.1 (by omega), a, H (by omega) hx.psi.aF (by omega), .inr (.inr (.inl rfl))⟩
    · exact .inr ⟨_, H (by omega) hx.psi.piF (by simp only [nmM]; omega), a, H (by omega) hx.psi.aF (by omega), .inr (.inl rfl)⟩

/-! ## SideMushroom -/

def nmS : T → Nat
  | .Z => 0
  | .P n b c => n + 1 + nmS b + nmS c

def enS : Nat → List T
  | 0 => [.Z]
  | k + 1 => .Z :: (List.range (k + 1)).flatMap fun n => (enS k).flatMap fun b => (enS k).map (.P n b)

theorem mem_enS : ∀ {x : T} {k}, nmS x ≤ k → x ∈ enS k
  | .Z, 0, _ | .Z, _ + 1, _ => List.mem_cons_self
  | .P n b c, 0, h => absurd h (by simp only [nmS]; omega)
  | .P n b c, k + 1, h => by
    simp only [nmS] at h
    simp only [enS, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    exact .inr ⟨n, by omega, b, mem_enS (by omega), c, mem_enS (by omega), rfl⟩

/-- 条件を満たす項だけを残した一覧 -/
def pick {A : Type} (p : A → Prop) [DecidablePred p] : List A → List {x // p x}
  | [] => []
  | a :: l => if h : p a then ⟨a, h⟩ :: pick p l else pick p l

theorem mem_pick {A : Type} {p : A → Prop} [DecidablePred p] {x : {x // p x}} : ∀ {l : List A}, x.1 ∈ l → x ∈ pick p l
  | a :: l, h => by
    rw [pick]
    split <;> rename_i hp
    · exact List.mem_cons.2 ((List.mem_cons.1 h).imp (fun h => Subtype.ext h) mem_pick)
    · exact mem_pick ((List.mem_cons.1 h).resolve_left fun e => hp (e ▸ x.2))

/-! ## ノルムの基本列 -/

instance : DecidableRel fun x y : MahloNF => x < y := fun x y => inferInstanceAs (Decidable (MahloOCF.lt x.1 y.1 = true))
instance : DecidableRel fun x y : MushNF => x < y := fun x y => decLt x.1 y.1
instance : DecidableEq MushNF := inferInstanceAs (DecidableEq {x // isOT x})

def MahloNF.nm : Nm fun x y : MahloNF => x < y where
  N x := nmM x.1
  enum k := pick _ (enM k)
  mem {a _} h := mem_pick (mem_enM a.2.1 h)
  z := ⟨.zero, rfl, MahloOCF.lt_iff_Lt.2 (MahloOCF.zero_lt nofun)⟩
  z_le a := if h : a.1 = .zero then .inl (Subtype.ext h) else .inr (MahloOCF.lt_iff_Lt.2 (MahloOCF.zero_lt h))
  z_min _ := Nat.zero_le _

def MushNF.nm : Nm fun x y : MushNF => x < y where
  N x := nmS x.1
  enum k := pick _ (enS k)
  mem h := mem_pick (mem_enS h)
  z := ⟨.Z, (isOT_iff _).2 ⟨trivial, trivial⟩⟩
  z_le a := (T.Z_le a.1).symm.imp (fun h => Subtype.ext h.symm) id
  z_min _ := Nat.zero_le _

theorem MahloNF.fs_nm : FS (fun x y : MahloNF => x < y) MahloNF.nm.fs := MahloNF.nm.isFS MahloNF.wo
theorem MushNF.fs_nm : FS (fun x y : MushNF => x < y) MushNF.nm.fs := MushNF.nm.isFS MushNF.wo

end SideMushroom
