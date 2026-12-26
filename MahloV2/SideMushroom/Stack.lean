import MahloV2.WF.Order

/-! 新しい ocf-mahlo の、和でない標準形 `x` に、項目の列 `stk x` を対応させる。

項目は崩壊の引数で、`Ω_ζ` は `ζ`、`Ξ_n(d)` は `d`、`Ψ_{Ξ_n(d)}(a)` は `d` と `a`、`Ψ_{Ω_c}(a)` は `a` だけを持つ（`en`）。
`x` を作るのに使う `x` 未満の項のうち最大のもの `par x` の列に、`x` の項目を積む。
積むときは、それより大きくない項目を末尾から落とす（`put`）。
同じ階の標準形の大小は、この列の辞書式順序と一致する（`stk_lt`）。 -/

namespace MahloOCF

open Tm

/-- 項目。`t` は種類（`Ω` は 1、`Ξ` は 2、`Ω_c` への崩壊は 0）、`o` は崩壊の引数（崩壊でなければ `none`） -/
structure Ent where
  t : Nat
  d : Tm
  o : Option Tm

/-- `l` の中の階が `n` のものの最大（なければ `0`） -/
def mx (n : Nat) : List Tm → Tm
  | [] => .zero
  | a :: l => if lev a = n ∧ Lt (mx n l) a then a else mx n l

/-- 先頭の加数 -/
def hd : Tm → Tm
  | .plus a _ => a
  | t => t

def en : Tm → Ent
  | .Om ζ => ⟨1, ζ, none⟩
  | .Xi _ d => ⟨2, d, none⟩
  | .Psi (.Xi _ d) a => ⟨2, d, some a⟩
  | .Psi _ a => ⟨0, .zero, some a⟩
  | _ => ⟨0, .zero, none⟩

def par : Tm → Tm
  | .Om ζ => hd ζ
  | .Xi n d => mx n (fr (.M n) d)
  | .Psi (.Xi n d) _ => mx n (fr (.M n) d)
  | .Psi (.Om c) _ => if isSucc c = true then omOf (predT c) else .zero
  | _ => .zero

/-- `(t, d)` の大小 -/
def dl (e f : Ent) : Prop := e.t < f.t ∨ e.t = f.t ∧ Lt e.d f.d

instance (e f : Ent) : Decidable (dl e f) := inferInstanceAs (Decidable (_ ∨ _))

def put (e : Ent) : List Ent → List Ent
  | [] => [e]
  | f :: s => if dl e f then f :: put e s else [e]

/-- `Ω`・`Ξ`・`Ψ` の形 -/
def nb : Tm → Prop
  | .Om _ | .Xi _ _ | .Psi _ _ => True
  | _ => False

instance (x : Tm) : Decidable (nb x) := by cases x <;> first | exact .isTrue trivial | exact .isFalse id

def oLt : Option Tm → Option Tm → Prop
  | some a, some b => Lt a b
  | some _, none => True
  | none, _ => False

/-- 項目の大小 -/
def eLt (e f : Ent) : Prop := dl e f ∨ e.t = f.t ∧ e.d = f.d ∧ oLt e.o f.o

/-- 項目の列の辞書式順序 -/
def LLt : List Ent → List Ent → Prop
  | _, [] => False
  | [], _ :: _ => True
  | e :: s, f :: r => eLt e f ∨ e = f ∧ LLt s r

variable {x y z u v w a b c d ζ ξ X : Tm} {n m k : Nat} {e f g : Ent} {s r p q : List Ent}

/-! ## 形と大きさ -/

theorem mx_mem : ∀ {l : List Tm}, mx n l = .zero ∨ mx n l ∈ l ∧ lev (mx n l) = n
  | [] => .inl rfl
  | a :: l => by
    rw [mx]
    split
    · exact .inr ⟨List.mem_cons_self, ‹_ ∧ _›.1⟩
    · exact (mx_mem (l := l)).imp id (.imp (List.mem_cons_of_mem _) id)

theorem size_hd : (hd ζ).size ≤ ζ.size := by cases ζ <;> simp only [hd, Tm.size] <;> omega

theorem size_mx {R : Tm} : (mx n (fr R d)).size ≤ d.size :=
  mx_mem.elim (fun h => h ▸ Tm.size_pos d) fun h => size_le_of_mem_subs (fr_spec h.1).1

theorem size_par (h : nb x) : (par x).size < x.size := by
  match x, h with
  | .Om ζ, _ => exact Nat.lt_succ_of_le size_hd
  | .Xi n d, _ => exact Nat.lt_succ_of_le size_mx
  | .Psi π a, _ =>
    have h := Tm.size_pos a
    match π with
    | .Xi n d => have := size_mx (n := n) (R := .M n) (d := d); simp only [par, Tm.size]; omega
    | .Om c =>
      rw [par]
      split
      · have := size_omOf_predT_lt ‹_›; simp only [Tm.size] at *; omega
      · simp only [Tm.size]; omega
    | .zero | .M _ | .plus _ _ | .Psi _ _ => simp only [par, Tm.size]; omega

def stk (x : Tm) : List Ent := if _h : nb x then put (en x) (stk (par x)) else []
termination_by x.size
decreasing_by exact size_par _h

theorem stk_nb (h : nb x) : stk x = put (en x) (stk (par x)) := by rw [stk, dite_eq_left h]
theorem stk_not (h : ¬ nb x) : stk x = [] := by rw [stk, dite_eq_right h]
theorem stk_zero : stk .zero = [] := stk_not id
theorem stk_M : stk (.M n) = [] := stk_not id

theorem nb.prin (h : nb x) : isPrincipal x = true := by cases x <;> first | rfl | exact h.elim
theorem nb.ne (h : nb x) : x ≠ .zero := by rintro rfl; exact h
theorem nb.bot (h : nb x) : isBot x = false := by cases x <;> first | rfl | exact h.elim

theorem nb_or_M (h : isPrincipal x = true) : nb x ∨ ∃ n, x = .M n := by
  cases x <;> first | exact .inl trivial | exact .inr ⟨_, rfl⟩ | cases h

theorem lev_hd : lev (hd ζ) = lev ζ := by cases ζ <;> rfl

theorem lev_omOf : lev (omOf ζ) = max 1 (lev ζ) ∨ lev (omOf ζ) = lev ζ := by
  unfold omOf; split
  · exact .inr rfl
  · exact .inl rfl

theorem dl.trans (h : dl e f) (h' : dl f g) (h1 : WNF e.d) (h2 : WNF f.d) (h3 : WNF g.d) : dl e g := by
  obtain h | ⟨h, k⟩ := h <;> obtain h' | ⟨h', k'⟩ := h'
  · exact .inl (Nat.lt_trans h h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h', transY h1 h2 h3 k k'⟩

/-! ## 列の補題 -/

theorem LLt_nil : ¬ LLt s [] := by cases s <;> exact id

theorem LLt_put (h : ∀ f, f ∈ s → ¬ dl e f → eLt f e) : LLt s (put e s) := by
  induction s with
  | nil => trivial
  | cons f s ih =>
    rw [put]
    split
    · exact .inr ⟨rfl, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩
    · exact .inl (h f List.mem_cons_self ‹_›)

theorem eLt.dl (h : eLt e f) (h' : dl f g) (h1 : WNF e.d) (h2 : WNF f.d) (h3 : WNF g.d) : MahloOCF.dl e g := by
  obtain h | ⟨h, k, _⟩ := h
  · exact h.trans h' h1 h2 h3
  · exact h'.imp (h ▸ ·) (.imp h.trans (k ▸ ·))

/-- `q` が `put f p` より前で `e < f` なら、`e` を積んでも前のまま -/
theorem put_lt (h : eLt e f) (he : WNF e.d) (hf : WNF f.d) : ∀ {q p : List Ent}, (∀ g, g ∈ p → WNF g.d) →
    LLt q (put f p) → LLt (put e q) (put f p) := by
  have h1 : ∀ {g : Ent} {q r}, eLt e g → LLt q (g :: r) → (∀ q', q = g :: q' → LLt q' r → LLt (put e q) (g :: r)) →
      LLt (put e q) (g :: r)
    | g, [], r, h, _, _ => .inl h
    | g, g' :: q, r, h, h', k => by
      obtain h' | ⟨rfl, h'⟩ := h'
      · rw [put]
        split
        · exact .inl h'
        · exact .inl h
      · exact k _ rfl h'
  intro q p
  induction p generalizing q with
  | nil => exact fun _ h' => h1 h h' fun _ _ h => (LLt_nil h).elim
  | cons g p ih =>
    intro hp h'
    have h2 := (h.dl · he hf (hp g List.mem_cons_self))
    rw [put] at h' ⊢
    split at h' <;> rename_i hg
    · rw [ite_eq_left hg]
      refine h1 (.inl (h2 hg)) h' fun q' e k => ?_
      rw [e, put, ite_eq_left (h2 hg)]
      exact .inr ⟨rfl, ih (fun g hg => hp g (List.mem_cons_of_mem _ hg)) k⟩
    · rw [ite_eq_right hg]
      exact h1 h h' fun _ _ h => (LLt_nil h).elim

theorem mem_put : ∀ {s : List Ent}, f ∈ put e s → f = e ∨ f ∈ s ∧ dl e f
  | [], h => .inl (List.mem_singleton.1 h)
  | g :: s, h => by
    rw [put] at h
    split at h
    · obtain rfl | h := List.mem_cons.1 h
      · exact .inr ⟨List.mem_cons_self, ‹_›⟩
      · exact (mem_put h).imp id (.imp (List.mem_cons_of_mem _) id)
    · exact .inl (List.mem_singleton.1 h)

/-! ## `par x` は `x` 未満 -/

theorem Lt.le_or (ha : WNF a) (hb : WNF b) (h : ¬ Lt a b) : Le b a :=
  (triY ha hb).elim (fun k => (h k).elim) (·.imp Eq.symm id)

theorem Le.trans_lt (ha : WNF a) (hb : WNF b) (hc : WNF c) (h : Le a b) (h' : Lt b c) : Lt a c :=
  h.elim (· ▸ h') (transY ha hb hc · h')

theorem le_mx : ∀ {l : List Tm}, (∀ w, w ∈ l → WNF w) → w ∈ l → lev w = n → Le w (mx n l)
  | a :: l, hl, hw, e => by
    have hl' : ∀ w, w ∈ l → WNF w := fun w h => hl w (List.mem_cons_of_mem _ h)
    have h0 : WNF (mx n l) := mx_mem.elim (fun h => h ▸ WNF.zero) fun h => hl' _ h.1
    have ha := hl a List.mem_cons_self
    rw [mx]
    obtain rfl | hw := List.mem_cons.1 hw
    · split <;> rename_i h
      · exact .inl rfl
      · exact Lt.le_or h0 ha fun k => h ⟨e, k⟩
    · have h1 := le_mx hl' hw e
      split
      · exact .inr (h1.trans_lt (hl' _ hw) h0 ha ‹_ ∧ _›.2)
      · exact h1

theorem wnf_fr {R : Tm} (hd : WNF d) (h : w ∈ fr R d) : WNF w := hd.of_mem_subs (fr_spec h).1

theorem wnf_mx {R : Tm} (hd : WNF d) : WNF (mx n (fr R d)) :=
  mx_mem.elim (fun h => h ▸ WNF.zero) fun h => wnf_fr hd h.1

theorem wnf_hd (h : WNF ζ) : WNF (hd ζ) := by cases ζ <;> first | exact h.plus.1 | exact h

theorem prin_hd (h : WNF ζ) (h0 : ζ ≠ .zero) : isPrincipal (hd ζ) = true := by
  cases ζ <;> first | exact h.plus.2.2.1 | exact (h0 rfl).elim | rfl

theorem hd_lt (h : WNF ζ) (hx : isPrincipal x = true) (h0 : ζ ≠ .zero) : Lt (hd ζ) x ↔ Lt ζ x := by
  cases ζ <;> first | exact (lt_plus_prin_iffY h hx).symm | exact Iff.rfl

theorem wnf_omOf (h : WNF ζ) : WNF (omOf ζ) := by
  unfold omOf; split
  · exact h
  · show isNF (.Om ζ) = true
    simp only [isNF, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨h, Bool.eq_false_of_ne_true ‹_›⟩

theorem prin_omOf : isPrincipal (omOf ζ) = true := by
  unfold omOf; split
  · exact fixed_principal ‹_›
  · rfl

theorem lt_om_self (h : WNF (.Om ζ)) : Lt ζ (.Om ζ) :=
  (goodYL (wnf_list1 h)).lt_om_selfS _ (mem_subsL_self (by simp))

/-- `Ξ`・`Ψ` の節点についての条件から、階が `n` 以下の項が `Ω` の不動点 `X` 未満になる -/
theorem lt_of_fr (hX : IsOF X) (hXw : WNF X) (hl : lev X = n) : ∀ {u}, WNF u → lev u ≤ n →
    (∀ w, w ∈ fr (.M n) u → Lt w X) → Lt u X
  | .zero, _, _, _ => zero_lt hX.ne_zero
  | .M k, hu, h, _ => bot_ltY rfl (hl ▸ h) hX.principal (by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hX <;> rfl) hXw
  | .plus a b, hu, h, hf => (lt_plus_prin_iffY hu hX.principal).2
      (lt_of_fr hX hXw hl hu.plus.1 h fun w hw => hf w (fr_mem_plus_l hw))
  | .Om ζ, hu, h, hf => (lt_om_OFG hX hXw).2
      (lt_of_fr hX hXw hl hu.om.1 (Nat.le_trans (Nat.le_max_right _ _) h) fun w hw => hf w (fr_mem_om hw))
  | .Xi k a, hu, h, hf => hf _ (fr_mem_xi_self
      ((lt_M_iffY hu (hl ▸ hX.lev_pos hXw)).2 h))
  | .Psi π a, hu, h, hf => hf _ (fr_mem_psi_self
      ((lt_M_iffY hu (hl ▸ hX.lev_pos hXw)).2 h))

theorem of_psi (h : WNF (.Psi (.Xi n d) a)) : WNF (.Xi n d) ∧ WNF d ∧ WNF a := ⟨h.psi.piF, h.psi.piF.xi.2.1, h.psi.aF⟩

/-- `Ξ_n(d)` やそこへの崩壊 `x` は、`d` の中の `M_n` 未満の節点より大きい -/
theorem fr_lt (hx : WNF x) (h : x = .Xi n d ∨ ∃ a, x = .Psi (.Xi n d) a) : ∀ w, w ∈ fr (.M n) d → Lt w x := by
  obtain rfl | ⟨a, rfl⟩ := h
  · exact k2xY hx
  · intro w hw
    have hp := hx.psi.piF
    exact k2tY hx w (fr_mem_xi (Lt.irrefl _) (fr_subG (fun v hv h =>
      (lt_M_iffY (hp.xi.2.1.of_mem_subs hv) hp.xi.1).2 (lev_le_of_lt_gen h)) hw (k2xY hp w hw)))

theorem lev_omOf_predT (hc : WNF c) (hs : isSucc c = true) : lev (omOf (predT c)) = max 1 (lev c) := by
  obtain ⟨ys, hys⟩ := summands_of_isSucc hs
  have h1 := summands_predT hc hys
  have h2 : max 1 (lev (predT c)) = max 1 (lev c) := by
    cases ys with
    | nil => rw [predT_of_summands hys, ← lev_head hys]; rfl
    | cons y ys => rw [← lev_head h1, ← lev_head hys]
  unfold omOf; split <;> rename_i h
  · rw [← h2, Nat.max_eq_right]
    exact lev_posY (predT_WNF hc hs) (by intro e; rw [e] at h; cases h)
  · exact h2

/-- 項目を持つ標準形 `x` の `par x` は、`0` か、同じ階の `x` 未満の和でない標準形 -/
theorem par_spec (hx : WNF x) (h : nb x) : par x = .zero ∨
    WNF (par x) ∧ isPrincipal (par x) = true ∧ lev (par x) = lev x ∧ Lt (par x) x := by
  have hm {n d} (e : x = .Xi n d ∨ ∃ a, x = .Psi (.Xi n d) a) (hd : WNF d) (hl : lev x = n) :
      mx n (fr (.M n) d) = .zero ∨ WNF (mx n (fr (.M n) d)) ∧ isPrincipal (mx n (fr (.M n) d)) = true ∧
        lev (mx n (fr (.M n) d)) = lev x ∧ Lt (mx n (fr (.M n) d)) x :=
    mx_mem.imp id fun k => ⟨wnf_fr hd k.1, by obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := fr_node k.1 <;> rw [h] <;> rfl,
      k.2.trans hl.symm, fr_lt hx e _ k.1⟩
  match x, h with
  | .Om ζ, _ =>
    by_cases h0 : ζ = .zero
    · subst h0; exact .inl rfl
    · have hz := hx.om.1
      refine .inr ⟨wnf_hd hz, prin_hd hz h0, ?_, (hd_lt hz rfl h0).2 (lt_om_self hx)⟩
      rw [par, lev_hd, lev, Nat.max_eq_right (lev_posY hz h0)]
  | .Xi n d, _ => exact hm (.inl rfl) hx.xi.2.1 rfl
  | .Psi π a, _ =>
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, d, rfl⟩ := hx.psi_shape
    · exact .inl rfl
    · rw [par, ite_eq_left hs]
      have hc := hx.psi.piF.om.1
      refine .inr ⟨wnf_omOf (predT_WNF hc hs), prin_omOf, lev_omOf_predT hc hs, ?_⟩
      exact (baseOf_om_succ hs).1 ((goodYL (wnf_list1 hx)).base_self (mem_subsL_self (by simp)))
    · exact hm (.inr ⟨a, rfl⟩) hx.psi.piF.xi.2.1 rfl

/-! ## 列の大小 -/

/-- 列の項目の `d` は、種類が 0 でなければもとの項より小さい -/
theorem ent_size : ∀ {x}, f ∈ stk x → f.t ≠ 0 → f.d.size < x.size := by
  intro x
  induction x using size_induction with
  | h x ih =>
    intro hf h0
    by_cases h : nb x
    · rw [stk_nb h] at hf
      obtain rfl | ⟨hf, _⟩ := mem_put hf
      · match x, h0 with
        | .Om ζ, _ | .Xi _ _, _ => exact Nat.lt_succ_self _
        | .Psi (.Xi _ _) a, _ => simp only [en, Tm.size]; omega
      · exact Nat.lt_trans (ih _ (size_par h) hf h0) (size_par h)
    · rw [stk_not h] at hf; cases hf

theorem ent_t (h : nb x) (h0 : (en x).t ≠ 0) (hf : f ∈ stk x) : f.t ≠ 0 := by
  rw [stk_nb h] at hf
  obtain rfl | ⟨_, hf | hf⟩ := mem_put hf <;> omega

/-- 積む項目と `t`・`d` が同じ項目は、下の列には無い -/
theorem no_tie (h : nb x) (hf : f ∈ stk (par x)) : ¬ (f.t = (en x).t ∧ f.d = (en x).d) := by
  rintro ⟨h1, h2⟩
  match x, h with
  | .Om ζ, _ =>
    have h3 := Nat.lt_of_lt_of_le (ent_size hf (by rw [h1]; exact Nat.one_ne_zero)) size_hd
    rw [h2] at h3; exact Nat.lt_irrefl _ h3
  | .Xi n d, _ =>
    have h3 := Nat.lt_of_lt_of_le (ent_size hf (by rw [h1]; exact Nat.noConfusion)) size_mx
    rw [h2] at h3; exact Nat.lt_irrefl _ h3
  | .Psi (.Xi n d) a, _ =>
    have h3 := Nat.lt_of_lt_of_le (ent_size hf (by rw [h1]; exact Nat.noConfusion)) size_mx
    rw [h2] at h3; exact Nat.lt_irrefl _ h3
  | .Psi (.Om c) a, _ =>
    rw [par] at hf
    split at hf
    · unfold omOf at hf
      split at hf <;> rename_i h
      · cases e : predT c <;> rw [e] at hf h <;> try cases h
        · rw [stk_M] at hf; cases hf
        · exact ent_t (x := .Xi _ _) trivial Nat.noConfusion hf h1
        · rename_i π _; cases π <;> cases h; exact ent_t (x := .Psi (.Xi _ _) _) trivial Nat.noConfusion hf h1
      · exact ent_t (x := .Om _) trivial Nat.noConfusion hf h1
    · rw [stk_zero] at hf; cases hf
  | .Psi .zero a, _ | .Psi (.M _) a, _ | .Psi (.plus _ _) a, _ | .Psi (.Psi _ _) a, _ =>
    rw [par] at hf <;> first | (rw [stk_zero] at hf; cases hf) | nofun

theorem wnf_en (hx : WNF x) (h : nb x) : WNF (en x).d ∧ ∀ a, (en x).o = some a → WNF a := by
  match x, h with
  | .Om ζ, _ => exact ⟨hx.om.1, nofun⟩
  | .Xi n d, _ => exact ⟨hx.xi.2.1, nofun⟩
  | .Psi π a, _ =>
    have ha : ∀ b, some a = some b → WNF b := fun b e => Option.some.inj e ▸ hx.psi.aF
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, d, rfl⟩ := hx.psi_shape
    · exact ⟨WNF.zero, ha⟩
    · exact ⟨WNF.zero, ha⟩
    · exact ⟨hx.psi.piF.xi.2.1, ha⟩

/-- `par` で受け継がれる性質 `Q` から出る項目の性質は、列のすべての項目で成り立つ -/
theorem stk_all {Q : Tm → Prop} {R : Ent → Prop} (h1 : ∀ x, Q x → nb x → par x ≠ .zero → Q (par x))
    (h2 : ∀ x, Q x → nb x → R (en x)) : ∀ {x}, Q x → f ∈ stk x → R f := by
  intro x
  induction x using size_induction with
  | h x ih =>
    intro hQ hf
    by_cases h : nb x
    · rw [stk_nb h] at hf
      obtain rfl | ⟨hf, _⟩ := mem_put hf
      · exact h2 x hQ h
      · by_cases h0 : par x = .zero
        · rw [h0, stk_zero] at hf; cases hf
        · exact ih _ (size_par h) (h1 x hQ h h0) hf
    · rw [stk_not h] at hf; cases hf

theorem not_lt_om_zero {c : Tm} (h : Lt x c) : c ≠ .zero := by rintro rfl; exact not_lt_zero _ h

theorem not_succ_fixed (h : omegaFixed ζ = true) (hs : isSucc ζ = true) : False := by
  obtain ⟨ys, e⟩ := summands_of_isSucc hs
  rw [summands_principal (fixed_principal h)] at e
  obtain _ | ⟨_, _ | _⟩ := ys <;> cases e
  cases h

/-- `Ω_ζ` を表す項が `z` 未満なら `ζ` も小さい -/
theorem omOf_lt (hz : WNF ζ) (hx : WNF x) : Lt (omOf ζ) x →
    (IsOF x → Lt ζ x) ∧ (∀ ξ, x = .Om ξ → Lt ζ ξ) ∧ ∀ c a, x = .Psi (.Om c) a → Lt ζ c := by
  unfold omOf; split <;> rename_i hf <;> intro h
  · refine ⟨fun _ => h, ?_, ?_⟩
    · rintro ξ rfl
      refine (triY hz hx.om.1).resolve_right fun k => ?_
      obtain rfl | k := k
      · exact nomatch hx.om.2.symm.trans hf
      obtain ⟨m, rfl⟩ | hX := fixed_shape hz hf
      · have := (lt_M_iffY hx.om.1 hz.M).1 k
        exact Lt.asymmY hz hx h ((lt_M_iffY hx hz.M).2 (Nat.max_le.2 ⟨hz.M, this⟩))
      · exact Lt.asymmY hz hx h ((lt_om_OFG hX hz).2 k)
    · rintro c a rfl
      have hc := hx.psi.piF.om.1
      refine (triY hz hc).resolve_right fun k => ?_
      have hl : Lt (.Psi (.Om c) a) ζ → False := Lt.asymmY hz hx h
      obtain rfl | k := k
      · obtain h | ⟨_, h, hs⟩ | ⟨_, _, h⟩ := hx.psi_shape <;> cases h
        · cases hf
        · exact not_succ_fixed hf hs
      obtain ⟨m, rfl⟩ | hX := fixed_shape hz hf
      · have := (lt_M_iffY hc hz.M).1 k
        exact hl ((lt_M_iffY hx hz.M).2 (Nat.max_le.2 ⟨hz.M, this⟩))
      · exact hl (transY hx (hx.psi.piF) hz (lt_psi_targetY hx) ((lt_om_OFG hX hz).2 k))
  · refine ⟨fun hX => (lt_om_OFG hX hx).1 h, ?_, ?_⟩
    · rintro ξ rfl; exact lt_om_iffG.1 h
    · rintro c a rfl; exact lt_om_psiOmG.1 h

theorem lt_pred_absurd (hc : WNF c) (hs : isSucc c = true) (hd : WNF d) (h : Lt d c) (h' : Lt (predT c) d) : False :=
  (lt_predT_iff hc hs hd).1 h' (by rw [swapY hd hc, h]; rfl)

/-- `par y < x < y`（同じ階）なら、`x` の項目は `y` の項目より小さい -/
theorem en_lt (hx : WNF x) (hy : WNF y) (nx : nb x) (ny : nb y) (hl : lev x = lev y)
    (hP : par y = .zero ∨ Lt (par y) x) (h : Lt x y) : eLt (en x) (en y) := by
  have G := goodYL (wnf_list2 hx hy)
  have mx : x ∈ subsL [x, y] := mem_subsL_self (by simp)
  have my : y ∈ subsL [x, y] := mem_subsL_self (by simp)
  -- 崩壊の引数の中の節点が `X` 未満
  have hfr {n d X} (hy' : y = .Xi n d ∨ ∃ a, y = .Psi (.Xi n d) a) (hd : WNF d) (hn : lev y = n) (hX : IsOF X)
      (hXw : WNF X) (hXl : lev X = n) (hP' : par y = .zero ∨ Lt (par y) X) : ∀ w, w ∈ fr (.M n) d → Lt w X := by
    have he : par y = MahloOCF.mx n (fr (.M n) d) := by obtain rfl | ⟨_, rfl⟩ := hy' <;> rfl
    intro w hw
    have hw' := wnf_fr hd hw
    have h1 : 1 ≤ n := hXl ▸ hX.lev_pos hXw
    obtain h | h := Nat.lt_or_eq_of_le ((lt_M_iffY hw' h1).1 (fr_spec hw).2)
    · exact lt_of_lev_lt' (hXl ▸ h)
    have h2 := le_mx (fun _ => wnf_fr hd) hw h
    rw [← he] at h2
    obtain hP' | hP' := hP'
    · rw [hP'] at h2
      obtain rfl | h2 := h2
      · exact zero_lt hX.ne_zero
      · exact (not_lt_zero _ h2).elim
    · refine h2.trans_lt hw' ?_ hXw hP'
      rw [he]; exact wnf_mx hd
  -- `Ξ` どうし
  have hxi {n d d'} (h1 : WNF (.Xi n d)) (h2 : WNF (.Xi n d')) (k : ∀ w, w ∈ fr (.M n) d' → Lt w (.Xi n d))
      (h : Lt (.Xi n d) (.Xi n d')) : Lt d d' := by
    have hd := h1.xi.2.1
    have hd' := h2.xi.2.1
    refine ((lt_xi_xi0 (by rintro rfl; exact Lt.irrefl _ h)).1 h).elim (·.1) fun ⟨k1, k2⟩ => ?_
    rw [inC_of_fr d' h2.xi.2.2 (fun v hv h => transY (hd'.of_mem_subs hv) hd' hd h k1)
      fun w hw => inC_of_lt_node (fr_node hw) (k w hw)] at k2
    cases k2
  have hbase {n d} (hd : WNF (.Xi n d)) (hx' : IsOF x) (hn : lev x = n) (k : ∀ w, w ∈ fr (.M n) d → Lt w x) :
      baseOf (.Xi n d) x = true :=
    (baseOf_xi_iff _ _ _).2 ⟨kTerm_lt (hn ▸ hx'.lev_pos hx) hx nx.prin nx.bot hn,
      inC_of_fr d hd.xi.2.2 (fun _ _ => id) fun w hw => inC_of_lt_node (fr_node hw) (k w hw)⟩
  have hom {c b} (e : y = .Psi (.Om c) b) (h0 : c ≠ .zero) : isSucc c = true ∧ Lt (omOf (predT c)) x := by
    subst e
    obtain e | ⟨_, e, hs⟩ | ⟨_, _, e⟩ := hy.psi_shape <;> cases e
    · exact (h0 rfl).elim
    · rw [par, ite_eq_left hs] at hP
      refine ⟨hs, hP.resolve_left fun e => ?_⟩
      have := prin_omOf (ζ := predT c)
      rw [e] at this; cases this
  obtain ⟨ξ, rfl⟩ | hX | ⟨c, a, rfl⟩ := shape_prinOF hx nx.prin nx.bot
  · obtain ⟨ζ, rfl⟩ | hY | ⟨c, b, rfl⟩ := shape_prinOF hy ny.prin ny.bot
    · exact .inl (.inr ⟨rfl, lt_om_iffG.1 h⟩)
    · obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hY <;> exact .inl (.inl (Nat.lt_succ_self _))
    · have h1 := lt_om_psiOmG.1 h
      obtain ⟨hs, h2⟩ := hom rfl (not_lt_om_zero h1)
      have hc := hy.psi.piF.om.1
      exact (lt_pred_absurd hc hs hx.om.1 h1 ((omOf_lt (predT_WNF hc hs) hx h2).2.1 _ rfl)).elim
  · obtain ⟨ζ, rfl⟩ | hY | ⟨c, b, rfl⟩ := shape_prinOF hy ny.prin ny.bot
    · have hz := hy.om.1
      have h1 := (G.lt_OF_omS hX mx (G.sub my (mem_subs_om _))).1 h
      have h0 := not_lt_om_zero h1
      refine (Lt.asymmY hx hz h1 ((hd_lt hz nx.prin h0).1 (hP.resolve_left fun e => ?_))).elim
      have := prin_hd hz h0
      rw [show hd ζ = .zero from e] at this; cases this
    · obtain ⟨n, d', rfl⟩ | ⟨n, d', b, rfl⟩ := hY
      · have hy' := hfr (.inl rfl) hy.xi.2.1 rfl hX hx hl hP
        obtain ⟨m, d, rfl⟩ | ⟨m, d, a, rfl⟩ := hX <;> obtain rfl : m = n := hl
        · exact .inl (.inr ⟨rfl, hxi hx hy hy' h⟩)
        · obtain h | h := (lt_psi_xiY (n := m) rfl).1 h
          · obtain h | h | h := triY hx.psi.piF hy
            · exact .inl (.inr ⟨rfl, hxi hx.psi.piF hy
                (fun w hw => transY (wnf_fr hy.xi.2.1 hw) hx hx.psi.piF (hy' w hw) (lt_psi_targetY hx)) h⟩)
            · cases h; exact .inr ⟨rfl, rfl, trivial⟩
            · rename_i k; exact (k (by rw [swapY hy hx.psi.piF, h]; rfl)).elim
          · rw [hbase hy (.inr ⟨_, _, _, rfl⟩) rfl hy'] at h; cases h
      · have hy0 := hy.psi.piF
        have hy' := hfr (.inr ⟨_, rfl⟩) hy0.xi.2.1 rfl hX hx hl hP
        obtain ⟨m, d, rfl⟩ | ⟨m, d, a, rfl⟩ := hX <;> obtain rfl : m = n := hl
        · exact .inl (.inr ⟨rfl, hxi hx hy0 hy' (transY hx hy hy0 h (lt_psi_targetY hy))⟩)
        · obtain ⟨h1, h2⟩ | ⟨_, _, h⟩ | ⟨h1, h2, _⟩ := (lt_psi_psiY (π := .Xi m d) (σ := .Xi m d') rfl).1 h
          · cases h1; exact .inr ⟨rfl, rfl, h2⟩
          · rw [hbase hy0 (.inr ⟨_, _, _, rfl⟩) rfl hy'] at h; cases h
          · refine .inl (.inr ⟨rfl, hxi hx.psi.piF hy0 (fun w hw => transY (wnf_fr hy0.xi.2.1 hw) hx hx.psi.piF
              (hy' w hw) (lt_psi_targetY hx)) ?_⟩)
            exact (triY hx.psi.piF hy0).resolve_right (·.elim h1 h2)
    · have h1 := (G.lt_OF_psiOmS hX mx my).1 h
      obtain ⟨hs, h2⟩ := hom rfl (not_lt_om_zero h1)
      have hc := hy.psi.piF.om.1
      exact (Lt.asymmY hx hc h1 ((baseOf_om_OF hc hs hX hx).1 ((baseOf_om_succ hs).2 h2))).elim
  · obtain ⟨ζ, rfl⟩ | hY | ⟨c', b, rfl⟩ := shape_prinOF hy ny.prin ny.bot
    · exact .inl (.inl (Nat.lt_succ_self _))
    · obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hY <;> exact .inl (.inl (Nat.zero_lt_succ _))
    · obtain rfl | h1 := G.le_of_lt_psiOm_psiOm mx my h
      · exact .inr ⟨rfl, rfl, lt_psi_psi_same.1 h⟩
      · obtain ⟨hs, h2⟩ := hom rfl (not_lt_om_zero h1)
        have hc := hy.psi.piF.om.1
        exact (lt_pred_absurd hc hs hx.psi.piF.om.1 h1 ((omOf_lt (predT_WNF hc hs) hx h2).2.2 _ _ rfl)).elim

theorem LLt.trans' (h : ∀ e f g, e ∈ p → f ∈ q → g ∈ r → eLt e f → eLt f g → eLt e g) (h1 : LLt p q) (h2 : LLt q r) :
    LLt p r := by
  induction p generalizing q r with
  | nil => cases r <;> first | trivial | exact LLt_nil h2
  | cons e p ih =>
    obtain _ | ⟨f, q⟩ := q
    · exact h1.elim
    obtain _ | ⟨g, r⟩ := r
    · exact h2.elim
    have hh := h e f g List.mem_cons_self List.mem_cons_self List.mem_cons_self
    obtain h1 | ⟨rfl, h1⟩ := h1 <;> obtain h2 | ⟨rfl, h2⟩ := h2
    · exact .inl (hh h1 h2)
    · exact .inl h1
    · exact .inl h2
    · exact .inr ⟨rfl, ih (fun e f g he hf hg => h e f g (List.mem_cons_of_mem _ he) (List.mem_cons_of_mem _ hf)
        (List.mem_cons_of_mem _ hg)) h1 h2⟩

/-- 項目の中身が標準形であること -/
def eW (e : Ent) : Prop := WNF e.d ∧ ∀ a, e.o = some a → WNF a

theorem eLt.trans (h : eLt e f) (h' : eLt f g) (h1 : eW e) (h2 : eW f) (h3 : eW g) : eLt e g := by
  obtain h' | ⟨a', b', c'⟩ := h'
  · exact .inl (h.dl h' h1.1 h2.1 h3.1)
  obtain (h | ⟨a, h⟩) | ⟨a, b, c⟩ := h
  · exact .inl (.inl (a' ▸ h))
  · exact .inl (.inr ⟨a.trans a', b' ▸ h⟩)
  · refine .inr ⟨a.trans a', b.trans b', ?_⟩
    obtain ⟨_, _, _ | x⟩ := e <;> obtain ⟨_, _, _ | y⟩ := f <;> obtain ⟨_, _, _ | z⟩ := g <;>
      first | exact c.elim | exact c'.elim | trivial | exact transY (h1.2 _ rfl) (h2.2 _ rfl) (h3.2 _ rfl) c c'

theorem eLt_irrefl : ¬ eLt e e := by
  rintro ((h | ⟨_, h⟩) | ⟨_, _, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact Lt.irrefl _ h
  · obtain ⟨_, _, _ | a⟩ := e
    · exact h
    · exact Lt.irrefl a h

theorem stk_eW (h : WNF x) (hf : f ∈ stk x) : eW f :=
  stk_all (Q := WNF) (fun _ h n h0 => ((par_spec h n).resolve_left h0).1) (fun _ h n => wnf_en h n) h hf

/-- 同じ階の和でない標準形の大小は、項目の列の大小 -/
theorem stk_lt (hx : WNF x) (hy : WNF y) (px : isPrincipal x = true) (py : isPrincipal y = true) (hl : lev x = lev y)
    (h : Lt x y) : LLt (stk x) (stk y) := by
  generalize hs : x.size + y.size = s
  induction s using Nat.strongRecOn generalizing x y with
  | _ s ih =>
  subst hs
  have ny : nb y := (nb_or_M py).resolve_right fun ⟨k, e⟩ => by
    subst e; exact not_lt_isBotY hl rfl hx hy ((lt_principal_iff px py).1 h)
  have hpy := size_par ny
  have h1 : LLt (stk (par y)) (stk y) := by
    rw [stk_nb ny]
    refine LLt_put fun f hf hn => ?_
    have hP : WNF (par y) := (par_spec hy ny).elim (fun h => h ▸ WNF.zero) (·.1)
    have h1 := (stk_eW hP hf).1
    have h2 := (wnf_en hy ny).1
    obtain h | h | h := Nat.lt_trichotomy (en y).t f.t
    · exact (hn (.inl h)).elim
    · obtain k | k | k := triY h2 h1
      · exact (hn (.inr ⟨h, k⟩)).elim
      · exact (no_tie ny hf ⟨h.symm, k.symm⟩).elim
      · exact .inl (.inr ⟨h.symm, k⟩)
    · exact .inl (.inl h)
  have hT {p q r : List Ent} (hp : ∀ f, f ∈ p → eW f) (hq : ∀ f, f ∈ q → eW f) (hr : ∀ f, f ∈ r → eW f) :
      LLt p q → LLt q r → LLt p r :=
    LLt.trans' fun e f g he hf hg h h' => h.trans h' (hp e he) (hq f hf) (hr g hg)
  have hP := par_spec hy ny
  by_cases hc : par y = .zero ∨ Lt (par y) x
  · obtain nx | ⟨k, rfl⟩ := nb_or_M px
    · rw [stk_nb ny, stk_nb nx]
      have hP' : WNF (par y) := hP.elim (fun h => h ▸ WNF.zero) (·.1)
      refine put_lt (en_lt hx hy nx ny hl hc h) (wnf_en hx nx).1 (wnf_en hy ny).1 (fun g hg => (stk_eW hP' hg).1) ?_
      rw [← stk_nb ny]
      obtain e | ⟨a, b, c, d⟩ := par_spec hx nx
      · rw [e, stk_zero, stk_nb ny]
        cases stk (par y) <;> rw [put] <;> first | trivial | split <;> trivial
      · exact ih _ (Nat.add_lt_add_right (size_par nx) _) a hy b py (c.trans hl) (transY a hx hy d h) rfl
    · rw [stk_M, stk_nb ny]
      cases stk (par y) <;> rw [put] <;> first | trivial | split <;> trivial
  · obtain ⟨a, b, c, d⟩ := hP.resolve_left fun h => hc (.inl h)
    obtain h' | rfl | h' := triY hx a
    · exact hT (fun f => stk_eW hx) (fun f => stk_eW a) (fun f => stk_eW hy)
        (ih _ (Nat.add_lt_add_left hpy _) hx a px b (hl.trans c.symm) h' rfl) h1
    · exact h1
    · exact (hc (.inr h')).elim

/-! ## 葉 -/

/-- `x` を階が `n` より大きい節だけ通って下りたときに着く、階が `n` 以下の項（`x` の葉）がすべて `p` を満たすこと -/
def Al (n : Nat) (p : Tm → Prop) : Tm → Prop
  | .zero => p .zero
  | .M k => k + 1 ≤ n → p (.M k)
  | .plus a b => (lev a ≤ n → p (.plus a b)) ∧ (n < lev a → Al n p a ∧ Al n p b)
  | .Om a => (max 1 (lev a) ≤ n → p (.Om a)) ∧ (n < max 1 (lev a) → Al n p a)
  | .Xi k a => (k ≤ n → p (.Xi k a)) ∧ (n < k → Al n p a)
  | .Psi π a => (lev π ≤ n → p (.Psi π a)) ∧ (n < lev π → Al n p π ∧ Al n p a)

variable {P Q : Tm → Prop} {N : Nat}

theorem Al.self (h : lev x ≤ n) : Al n P x ↔ P x := by
  cases x with
  | zero => exact .rfl
  | M => exact ⟨fun k => k h, fun k _ => k⟩
  | _ => exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun h' => absurd h (Nat.not_le_of_lt h')⟩⟩

theorem Al.up (hn : n ≤ N) : ∀ {x}, Al n P x → Al N (Al n P) x
  | .zero, h => h
  | .M _, h => fun _ => h
  | .plus _ _, h => ⟨fun _ => h, fun k => (h.2 (Nat.lt_of_le_of_lt hn k)).imp (up hn) (up hn)⟩
  | .Om _, h => ⟨fun _ => h, fun k => up hn (h.2 (Nat.lt_of_le_of_lt hn k))⟩
  | .Xi _ _, h => ⟨fun _ => h, fun k => up hn (h.2 (Nat.lt_of_le_of_lt hn k))⟩
  | .Psi _ _, h => ⟨fun _ => h, fun k => (h.2 (Nat.lt_of_le_of_lt hn k)).imp (up hn) (up hn)⟩

theorem Al.imp (h : ∀ u, P u → Q u) : ∀ {x}, Al n P x → Al n Q x
  | .zero, k => h _ k
  | .M _, k => fun l => h _ (k l)
  | .plus _ _, k => ⟨fun l => h _ (k.1 l), fun l => (k.2 l).imp (imp h) (imp h)⟩
  | .Om _, k => ⟨fun l => h _ (k.1 l), fun l => imp h (k.2 l)⟩
  | .Xi _ _, k => ⟨fun l => h _ (k.1 l), fun l => imp h (k.2 l)⟩
  | .Psi _ _, k => ⟨fun l => h _ (k.1 l), fun l => (k.2 l).imp (imp h) (imp h)⟩

theorem Al.and : ∀ {x}, Al n P x → Al n Q x → Al n (fun u => P u ∧ Q u) x
  | .zero, k, k' => ⟨k, k'⟩
  | .M _, k, k' => fun l => ⟨k l, k' l⟩
  | .plus _ _, k, k' => ⟨fun l => ⟨k.1 l, k'.1 l⟩, fun l => ⟨(k.2 l).1.and (k'.2 l).1, (k.2 l).2.and (k'.2 l).2⟩⟩
  | .Om _, k, k' => ⟨fun l => ⟨k.1 l, k'.1 l⟩, fun l => (k.2 l).and (k'.2 l)⟩
  | .Xi _ _, k, k' => ⟨fun l => ⟨k.1 l, k'.1 l⟩, fun l => (k.2 l).and (k'.2 l)⟩
  | .Psi _ _, k, k' => ⟨fun l => ⟨k.1 l, k'.1 l⟩, fun l => ⟨(k.2 l).1.and (k'.2 l).1, (k.2 l).2.and (k'.2 l).2⟩⟩

/-- 出てくる階の上限 -/
def hb : Tm → Nat
  | .zero => 0
  | .M n => n + 1
  | .plus a b => max (hb a) (hb b)
  | .Om a => max 1 (hb a)
  | .Xi n a => max n (hb a)
  | .Psi π a => max (hb π) (hb a)

/-- 番号が `b` 以下、大きさが `s` 以下の標準形 -/
structure Ok (b s : Nat) (u : Tm) : Prop where
  w : WNF u
  b : hb u ≤ b
  s : u.size ≤ s

theorem lev_hb : lev x ≤ hb x := by
  induction x <;> simp only [lev, hb] <;> omega

theorem Ok.mono {b s s' : Nat} (h : Ok b s u) (h' : s ≤ s') : Ok b s' u := ⟨h.w, h.b, Nat.le_trans h.s h'⟩

theorem Al.of {b s : Nat} : ∀ {x}, Ok b s x → Al n (fun u => Ok b s u ∧ lev u ≤ n) x
  | .zero, h => ⟨h, Nat.zero_le _⟩
  | .M _, h => fun l => ⟨h, l⟩
  | .plus a b, h => ⟨fun l => ⟨h, l⟩, fun _ => by
      have h1 := h.b; have h2 := h.s; simp only [hb, Tm.size] at h1 h2
      exact ⟨of ⟨h.w.plus.1, by omega, by omega⟩, of ⟨h.w.plus.2.1, by omega, by omega⟩⟩⟩
  | .Om a, h => ⟨fun l => ⟨h, l⟩, fun _ => by
      have h1 := h.b; have h2 := h.s; simp only [hb, Tm.size] at h1 h2
      exact of ⟨h.w.om.1, by omega, by omega⟩⟩
  | .Xi _ a, h => ⟨fun l => ⟨h, l⟩, fun _ => by
      have h1 := h.b; have h2 := h.s; simp only [hb, Tm.size] at h1 h2
      exact of ⟨h.w.xi.2.1, by omega, by omega⟩⟩
  | .Psi _ a, h => ⟨fun l => ⟨h, l⟩, fun _ => by
      have h1 := h.b; have h2 := h.s; simp only [hb, Tm.size] at h1 h2
      exact ⟨of ⟨h.w.psi.piF, by omega, by omega⟩, of ⟨h.w.psi.aF, by omega, by omega⟩⟩⟩

/-! ### 項目と `par x` の葉 -/

theorem isSucc_plus (hb : b ≠ .zero) : isSucc (.plus a b) = isSucc b := by
  unfold isSucc
  rw [summands_plus]
  cases h : summands b with
  | nil => exact absurd h (summands_ne_nil hb)
  | cons c l => rw [List.getLast?_cons_cons]

theorem predT_plus (hb : b ≠ .zero) :
    predT (.plus a b) = if (summands b).dropLast = [] then a else .plus a (predT b) := by
  unfold predT
  rw [summands_plus]
  cases h : summands b with
  | nil => exact absurd h (summands_ne_nil hb)
  | cons c l =>
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    cases h : (c :: l).dropLast <;> rfl

/-- `predT` で閉じた `P` については、`c` の葉から `predT c` の葉が出る -/
theorem Al.pred (hP : ∀ c, isSucc c = true → P c → P (predT c)) : ∀ {c}, WNF c → isSucc c = true → Al n P c →
    Al n P (predT c)
  | .plus a b, h, hs, k => by
    have hb := h.plus.2.2.2
    by_cases hl : lev a ≤ n
    · have h1 := hP _ hs (k.1 hl)
      rw [predT_plus hb] at h1 ⊢
      split at h1 <;> rename_i h2
      · rw [ite_eq_left h2]; exact (self (x := a) hl).2 h1
      · rw [ite_eq_right h2]; exact (self (x := .plus a _) hl).2 h1
    · have hl := Nat.lt_of_not_le hl
      have ⟨h1, h2⟩ := k.2 hl
      rw [predT_plus hb]
      split
      · exact h1
      · exact ⟨fun h => absurd h (Nat.not_le_of_lt hl), fun _ => ⟨h1, pred hP h.plus.2.1 (isSucc_plus hb ▸ hs) h2⟩⟩
  | .Psi π a, h, hs, k => by
    have e : Tm.Psi π a = one := by simpa [isSucc, summands] using hs
    cases e
    by_cases hl : 1 ≤ n
    · exact hP _ hs ((self hl).1 k)
    · exact (k.2 (Nat.lt_of_not_le hl)).2

theorem lt_plus_r (h : WNF (.plus a b)) : Lt b (.plus a b) :=
  (goodYL (wnf_list1 h)).lt_plus_right (mem_subsL_self (by simp))

theorem lev_plus (h : WNF (.plus a b)) : lev b ≤ lev a := lev_le_of_lt_gen (y := .plus a b) (lt_plus_r h)

theorem not_lt_M (hx : WNF x) (hN : 1 ≤ N) (h : ¬ Lt x (.M N)) : N < lev x :=
  Nat.lt_of_not_le fun k => h ((lt_M_iffY hx hN).2 k)

theorem lev_fr (hN : 1 ≤ N) : ∀ {d}, WNF d → w ∈ fr (.M N) d → lev w = N → N ≤ lev d
  | .plus a b, h, hw, e => by
    rw [MahloOCF.fr, List.mem_append] at hw
    exact hw.elim (lev_fr (d := a) hN h.plus.1 · e) fun hw => Nat.le_trans (lev_fr hN h.plus.2.1 hw e) (lev_plus (a := a) h)
  | .Om a, h, hw, e => Nat.le_trans (lev_fr hN h.om.1 hw e) (Nat.le_max_right _ _)
  | .Xi k a, h, hw, e | .Psi k a, h, hw, e => by
    rw [MahloOCF.fr] at hw
    split at hw
    · rw [← List.mem_singleton.1 hw, e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (not_lt_M h hN ‹_›)

/-- 階が `N` の前線の節点の葉は、もとの項の葉 -/
theorem Al.fr (hn : n < N) : ∀ {d}, WNF d → w ∈ fr (.M N) d → lev w = N → Al n P d → Al n P w
  | .plus a b, h, hw, e, k => by
    have h1 : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
    have k := k.2 (Nat.lt_of_lt_of_le hn (lev_fr (d := .plus a b) h1 h hw e))
    rw [MahloOCF.fr, List.mem_append] at hw
    exact hw.elim (fr hn h.plus.1 · e k.1) (fr hn h.plus.2.1 · e k.2)
  | .Om a, h, hw, e, k =>
    fr hn h.om.1 hw e (k.2 (Nat.lt_of_lt_of_le hn (lev_fr (Nat.lt_of_le_of_lt (Nat.zero_le _) hn) h hw e)))
  | .Xi j a, h, hw, e, k => by
    have h1 : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
    rw [MahloOCF.fr] at hw
    split at hw
    · rw [List.mem_singleton.1 hw]; exact k
    · exact fr hn h.xi.2.1 hw e (k.2 (Nat.lt_trans hn (not_lt_M h h1 ‹_›)))
  | .Psi π a, h, hw, e, k => by
    have h1 : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
    rw [MahloOCF.fr] at hw
    split at hw
    · rw [List.mem_singleton.1 hw]; exact k
    · have k := k.2 (Nat.lt_trans hn (not_lt_M (x := .Psi π a) h h1 ‹_›))
      exact (List.mem_append.1 hw).elim (fr hn h.psi.piF · e k.1) (fr hn h.psi.aF · e k.2)

/-- `0` と `predT` で閉じた性質 -/
structure Cl (P : Tm → Prop) : Prop where
  z : P .zero
  p : ∀ c, isSucc c = true → P c → P (predT c)

/-- `x` の葉について成り立つことは、`x` の項目と `par x` の葉でも成り立つ -/
theorem Al.node (hC : Cl P) (hx : WNF x) (nx : nb x) (hn : n < lev x) (h : Al n P x) :
    Al n P (en x).d ∧ (∀ a, (en x).o = some a → Al n P a) ∧ (par x ≠ .zero → Al n P (par x)) := by
  have hz : Al n P .zero := hC.z
  have h1 : 1 ≤ lev x := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  match x, nx with
  | .Om ζ, _ =>
    have h := h.2 hn
    refine ⟨h, nofun, fun h0 => ?_⟩
    cases ζ with
    | plus a b =>
      refine (h.2 (Nat.lt_of_lt_of_le hn ?_)).1
      exact Nat.max_le.2 ⟨lev_posY (t := .plus a b) hx.om.1 (by nofun), Nat.le_refl _⟩
    | _ => exact h
  | .Xi k d, _ => exact ⟨h.2 hn, nofun, fun h0 =>
      have k := mx_mem.resolve_left h0; Al.fr hn hx.xi.2.1 k.1 k.2 (h.2 hn)⟩
  | .Psi π a, _ =>
    have ⟨h2, h3⟩ := h.2 hn
    have ha : ∀ b, some a = some b → Al n P b := fun b e => Option.some.inj e ▸ h3
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨k, d, rfl⟩ := hx.psi_shape
    · exact ⟨hz, ha, fun h => (h rfl).elim⟩
    · refine ⟨hz, ha, fun _ => ?_⟩
      have h4 := Al.pred hC.p hx.psi.piF.om.1 hs (h2.2 hn)
      rw [par, ite_eq_left hs]
      have h5 : n < lev (omOf (predT c)) := lev_omOf_predT hx.psi.piF.om.1 hs ▸ hn
      unfold omOf at h5 ⊢; split
      · exact h4
      · rw [ite_eq_right ‹_›] at h5
        exact ⟨fun h => absurd h (Nat.not_le_of_lt h5), fun _ => h4⟩
    · exact ⟨h2.2 hn, ha, fun h0 =>
        have k := mx_mem.resolve_left h0; Al.fr hn hx.psi.piF.xi.2.1 k.1 k.2 (h2.2 hn)⟩

/-! ### 番号と大きさの上限 -/

theorem hb_subs : ∀ {x w}, w ∈ subs x → hb w ≤ hb x
  | .plus a b, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := (List.mem_append.1 h).imp hb_subs hb_subs; simp only [hb]; omega
  | .Om a, w, h | .Xi _ a, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := hb_subs h; simp only [hb]; omega
  | .Psi π a, w, h => by
    obtain rfl | h := List.mem_cons.1 h
    · exact Nat.le_refl _
    · have := (List.mem_append.1 h).imp hb_subs hb_subs; simp only [hb]; omega
  | .zero, w, h | .M _, w, h => by rw [List.mem_singleton.1 h]; exact Nat.le_refl _

theorem hb_pred : ∀ {c}, WNF c → isSucc c = true → hb (predT c) ≤ hb c
  | .plus a b, h, hs => by
    have hb := h.plus.2.2.2
    rw [predT_plus hb]
    split
    · simp only [MahloOCF.hb]; omega
    · have := hb_pred h.plus.2.1 (isSucc_plus hb ▸ hs); simp only [MahloOCF.hb]; omega
  | .Psi π a, h, hs => by
    have e : Tm.Psi π a = one := by simpa [isSucc, summands] using hs
    cases e; exact Nat.zero_le _

theorem Ok.pred {b s : Nat} (h : Ok b s c) (hs : isSucc c = true) : Ok b s (predT c) :=
  ⟨predT_WNF h.w hs, Nat.le_trans (hb_pred h.w hs) h.b, by have := size_predT_of_isSucc hs; have := h.s; omega⟩

theorem Ok.zero {b s : Nat} (hs : 1 ≤ s) : Ok b s .zero := ⟨WNF.zero, Nat.zero_le _, hs⟩

/-- 項目と `par x` は、`x` より小さい標準形で、番号の上限は `x` のもの以下 -/
theorem Ok.node {b s : Nat} (h : Ok b (s + 1) x) (nx : nb x) :
    Ok b s (en x).d ∧ (∀ a, (en x).o = some a → Ok b s a) ∧ Ok b s (par x) := by
  have hsp := size_par nx
  have hP : WNF (par x) := (par_spec h.w nx).elim (fun h => h ▸ WNF.zero) (·.1)
  have ⟨hw, hw'⟩ := wnf_en h.w nx
  have h1 := h.b
  have h2 := h.s
  have ho {ζ : Tm} (k : hb ζ ≤ b) (hb1 : 1 ≤ b) : hb (omOf ζ) ≤ b := by
    unfold omOf; split
    · exact k
    · exact Nat.max_le.2 ⟨hb1, k⟩
  suffices H : hb (en x).d ≤ b ∧ (en x).d.size ≤ s ∧ (∀ a, (en x).o = some a → hb a ≤ b ∧ a.size ≤ s) ∧ hb (par x) ≤ b from
    ⟨⟨hw, H.1, H.2.1⟩, fun a e => ⟨hw' a e, (H.2.2.1 a e).1, (H.2.2.1 a e).2⟩, hP, H.2.2.2, by omega⟩
  match x, nx with
  | .Om ζ, _ =>
    simp only [MahloOCF.hb, Tm.size] at h1 h2
    refine ⟨(by omega : hb ζ ≤ b), (by omega : ζ.size ≤ s), nofun, ?_⟩
    cases ζ <;> simp only [par, MahloOCF.hd, MahloOCF.hb] at * <;> omega
  | .Xi k d, _ =>
    simp only [MahloOCF.hb, Tm.size] at h1 h2
    refine ⟨(by omega : hb d ≤ b), (by omega : d.size ≤ s), nofun, ?_⟩
    obtain h | h := mx_mem (n := k) (l := fr (.M k) d)
    · rw [par, h]; exact Nat.zero_le _
    · exact Nat.le_trans (hb_subs (fr_spec h.1).1) (by omega)
  | .Psi π a, _ =>
    have ha : hb a ≤ b ∧ a.size ≤ s := by
      simp only [MahloOCF.hb, Tm.size] at h1 h2; exact ⟨by omega, by omega⟩
    have ha' : ∀ b', some a = some b' → hb b' ≤ b ∧ b'.size ≤ s := fun b e => Option.some.inj e ▸ ha
    have h0 : 1 ≤ s := Nat.le_trans (Tm.size_pos a) ha.2
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨k, d, rfl⟩ := h.w.psi_shape
    · exact ⟨Nat.zero_le _, h0, ha', Nat.zero_le _⟩
    · refine ⟨Nat.zero_le _, h0, ha', ?_⟩
      simp only [MahloOCF.hb] at h1
      show hb (if isSucc c = true then omOf (predT c) else .zero) ≤ b
      rw [ite_eq_left hs]
      exact ho (Nat.le_trans (hb_pred h.w.psi.piF.om.1 hs) (by omega)) (by omega)
    · simp only [MahloOCF.hb, Tm.size] at h1 h2
      refine ⟨(by omega : hb d ≤ b), (by omega : d.size ≤ s), ha', ?_⟩
      obtain h | h := mx_mem (n := k) (l := fr (.M k) d)
      · rw [par, h]; exact Nat.zero_le _
      · exact Nat.le_trans (hb_subs (fr_spec h.1).1) (by omega)

/-! ### 葉と `x` の大小 -/

theorem Al.of_fr (hX : IsOF X) (hXw : WNF X) (hl : lev X = n) : ∀ {d}, WNF d → (∀ w, w ∈ MahloOCF.fr (.M n) d → Lt w X) →
    Al n (Lt · X) d := by
  have h1 : 1 ≤ n := hl ▸ hX.lev_pos hXw
  intro d
  induction d with
  | zero => exact fun _ _ => zero_lt hX.ne_zero
  | M k => exact fun h hf l => lt_of_fr hX hXw hl h l hf
  | plus a b iha ihb =>
    exact fun h hf => ⟨fun l => lt_of_fr hX hXw hl h l hf, fun _ => ⟨iha h.plus.1 fun w hw => hf w (fr_mem_plus_l hw),
      ihb h.plus.2.1 fun w hw => hf w (fr_mem_plus_r hw)⟩⟩
  | Om a ih => exact fun h hf => ⟨fun l => lt_of_fr hX hXw hl h l hf, fun _ => ih h.om.1 fun w hw => hf w (fr_mem_om hw)⟩
  | Xi k a ih => exact fun h hf => ⟨fun l => lt_of_fr hX hXw hl h l hf, fun l => ih h.xi.2.1 fun w hw =>
      hf w (fr_mem_xi (fun k => absurd l (Nat.not_lt_of_le ((lt_M_iffY h h1).1 k))) hw)⟩
  | Psi π a ih ih' => exact fun h hf => ⟨fun l => lt_of_fr hX hXw hl h l hf, fun l =>
      have hn := fun k => absurd l (Nat.not_lt_of_le ((lt_M_iffY h h1).1 k))
      ⟨ih h.psi.piF fun w hw => hf w (fr_mem_psi_p hn hw), ih' h.psi.aF fun w hw => hf w (fr_mem_psi_a hn hw)⟩⟩

/-- `x` の項目の `d` の葉は `x` 未満 -/
theorem Al.lt (hx : WNF x) (nx : nb x) : Al (lev x) (Lt · x) (en x).d := by
  match x, nx with
  | .Om ζ, _ => exact (self (Nat.le_max_right _ _)).2 (lt_om_self hx)
  | .Xi k d, _ => exact of_fr (.inl ⟨_, _, rfl⟩) hx rfl hx.xi.2.1 (fr_lt hx (.inl rfl))
  | .Psi π a, _ =>
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨k, d, rfl⟩ := hx.psi_shape
    · exact zero_lt nofun
    · exact zero_lt nofun
    · exact of_fr (.inr ⟨_, _, _, rfl⟩) hx rfl hx.psi.piF.xi.2.1 (fr_lt hx (.inr ⟨_, rfl⟩))

theorem Al.inC {g : Tm} : ∀ {a}, inC a g x = true → Al (lev x) (fun u => MahloOCF.inC u g x = true) a
  | .zero, h => h
  | .M _, h => fun _ => h
  | .plus a b, h => ⟨fun _ => h, fun _ => by
      rw [inC_plus, Bool.and_eq_true] at h; exact ⟨inC h.1, inC h.2⟩⟩
  | .Om a, h => ⟨fun _ => h, fun _ => by rw [inC_om] at h; exact inC h⟩
  | .Xi k a, h => ⟨fun _ => h, fun l => inC ((inC_xi_iff.1 h).resolve_left fun k =>
      absurd l (Nat.not_lt_of_le (lev_le_of_lt_gen k))).1⟩
  | .Psi π a, h => ⟨fun _ => h, fun l =>
      have h := (inC_psi_iff.1 h).resolve_left fun k => absurd l (Nat.not_lt_of_le (lev_le_of_lt_gen (w := .Psi π a) k))
      ⟨inC h.1, inC h.2.1⟩⟩

theorem inC_of_lt {g : Tm} (hx : WNF x) : ∀ {z}, WNF z → Lt z x → inC z g x = true
  | .zero, _, _ => inC_zero _ _
  | .M _, _, _ => inC_M _ _ _
  | .plus a b, h, l => by
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨inC_of_lt hx h.plus.1 (transY h.plus.1 h hx (lt_plus_leftY h) l),
      inC_of_lt hx h.plus.2.1 (transY h.plus.2.1 h hx (lt_plus_r h) l)⟩
  | .Om a, h, l => by rw [inC_om]; exact inC_of_lt hx h.om.1 (transY h.om.1 h hx (lt_om_self h) l)
  | .Xi _ _, _, l => inC_xi_iff.2 (.inl l)
  | .Psi _ _, _, l => inC_psi_iff.2 (.inl l)

theorem inC_pred {g : Tm} : ∀ {c}, WNF c → isSucc c = true → inC c g x = true → inC (predT c) g x = true
  | .plus a b, h, hs, k => by
    have hb := h.plus.2.2.2
    rw [inC_plus, Bool.and_eq_true] at k
    rw [predT_plus hb]
    split
    · exact k.1
    · rw [inC_plus, Bool.and_eq_true]; exact ⟨k.1, inC_pred h.plus.2.1 (isSucc_plus hb ▸ hs) k.2⟩
  | .Psi π a, h, hs, k => by
    have e : Tm.Psi π a = one := by simpa [isSucc, summands] using hs
    cases e; exact inC_zero _ _

/-- `y ∈ C(g, x)` は `par y` に受け継がれる -/
theorem inC_par {g : Tm} (hx : WNF x) (hy : WNF y) (ny : nb y) (h : inC y g x = true)
    (h0 : par y ≠ .zero) : inC (par y) g x = true := by
  have hp := (par_spec hy ny).resolve_left h0
  by_cases k : Lt y x
  · exact inC_of_lt hx hp.1 (transY hp.1 hy hx hp.2.2.2 k)
  have hl : lev x ≤ lev y := Nat.le_of_not_lt fun h => k (lt_of_lev_lt' h)
  have hm {n d} (hd : WNF d) (hn : lev y = n) (h : inC d g x = true) (h0 : mx n (fr (.M n) d) ≠ .zero) :
      inC (mx n (fr (.M n) d)) g x = true := by
    refine fr_of_inC d (fun w hw h1 h2 => h1 ?_) h _ (mx_mem.resolve_left h0).1
    have := lev_le_of_lt_gen h2
    exact (lt_M_iffY (hd.of_mem_subs hw) (hn ▸ lev_posY hy ny.ne)).2 (by omega)
  match y, ny with
  | .Om ζ, _ =>
    rw [inC_om] at h
    cases ζ with
    | plus a b => rw [inC_plus, Bool.and_eq_true] at h; exact h.1
    | _ => exact h
  | .Xi n d, _ => exact hm hy.xi.2.1 rfl ((inC_xi_iff.1 h).resolve_left k).1 h0
  | .Psi π a, _ =>
    have h1 := ((inC_psi_iff.1 h).resolve_left k).1
    obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, d, rfl⟩ := hy.psi_shape
    · exact (h0 rfl).elim
    · rw [par, ite_eq_left hs]
      have h2 := inC_pred hy.psi.piF.om.1 hs (by rw [inC_om] at h1; exact h1)
      unfold omOf; split
      · exact h2
      · rw [inC_om]; exact h2
    · refine hm hy.psi.piF.xi.2.1 rfl ((inC_xi_iff.1 h1).resolve_left fun k' => k ?_).1 h0
      exact transY hy hy.psi.piF hx (lt_psi_targetY hy) k'

/-! ### 列の前の部分 -/

theorem put_pre : ∀ {s c : List Ent}, put e s = c ++ f :: r → put e s = c ++ [f] ∧ f = e ∨ ∃ r', s = c ++ f :: r'
  | [], [], h => by cases h; exact .inl ⟨rfl, rfl⟩
  | [], _ :: c, h => by cases c <;> cases h
  | g :: s, c, h => by
    rw [put] at h ⊢
    split at h <;> rename_i k
    · rw [ite_eq_left k]
      obtain _ | ⟨c0, c⟩ := c
      · cases h; exact .inr ⟨s, rfl⟩
      · obtain ⟨h1, h2⟩ := List.cons.inj h
        subst h1
        exact (put_pre h2).imp (.imp (congrArg _) id) fun ⟨r', h⟩ => ⟨r', congrArg (g :: ·) h⟩
    · rw [ite_eq_right k]
      obtain _ | ⟨c0, c⟩ := c
      · cases h; exact .inl ⟨rfl, rfl⟩
      · cases c <;> cases h

theorem put_snoc : ∀ {s : List Ent}, ∃ c, put e s = c ++ [e] ∧ (c = [] ∨ ∃ c' f r, c = c' ++ [f] ∧ s = c' ++ f :: r ∧ dl e f)
  | [] => ⟨[], rfl, .inl rfl⟩
  | g :: s => by
    rw [put]
    split <;> rename_i k
    · obtain ⟨c, h, h'⟩ := put_snoc (s := s)
      refine ⟨g :: c, congrArg (g :: ·) h, .inr ?_⟩
      obtain rfl | ⟨c', f, r, rfl, rfl, h'⟩ := h'
      · exact ⟨[], g, s, rfl, rfl, k⟩
      · exact ⟨g :: c', f, r, rfl, rfl, h'⟩
    · exact ⟨[], rfl, .inl rfl⟩

/-- 列の前の部分は、`par` でたどれる項の列 -/
theorem stk_pre {Q : Tm → Prop} (hQ : ∀ x, Q x → nb x → par x ≠ .zero → Q (par x)) {c : List Ent} : ∀ {x}, Q x →
    stk x = c ++ f :: r → ∃ y, Q y ∧ nb y ∧ stk y = c ++ [f] ∧ f = en y := by
  intro x
  induction x using size_induction generalizing r with
  | h x ih =>
    intro h e
    by_cases nx : nb x
    · rw [stk_nb nx] at e
      obtain ⟨h1, h2⟩ | ⟨r', h1⟩ := put_pre e
      · exact ⟨x, h, nx, by rw [stk_nb nx, h1], h2⟩
      · by_cases h0 : par x = .zero
        · rw [h0, stk_zero] at h1; cases c <;> cases h1
        · exact ih _ (size_par nx) (hQ x h nx h0) h1
    · rw [stk_not nx] at e; cases c <;> cases e

/-- 列の最後は `x` の項目。その前の部分も、`par x` からたどれる項の列になる -/
theorem stk_snoc {Q : Tm → Prop} (hQ : ∀ x, Q x → nb x → par x ≠ .zero → Q (par x)) (h : par x ≠ .zero → Q (par x))
    (nx : nb x) : ∃ c, stk x = c ++ [en x] ∧ (c = [] ∨ ∃ y, Q y ∧ nb y ∧ stk y = c ∧ dl (en x) (en y)) := by
  obtain ⟨c, h1, h2⟩ := put_snoc (e := en x) (s := stk (par x))
  refine ⟨c, by rw [stk_nb nx, h1], h2.imp id fun ⟨c', f, r, h3, h4, h5⟩ => ?_⟩
  by_cases h0 : par x = .zero
  · rw [h0, stk_zero] at h4; cases c' <;> cases h4
  · obtain ⟨y, h6, h7, h8, rfl⟩ := stk_pre hQ (h h0) h4
    exact ⟨y, h6, h7, h8.trans h3.symm, h5⟩

/-- `v ∈ C(g, x)` の列の項目の引数は、`g` より小さいか、その項目までの列が `x` の列より小さい -/
theorem stk_bd {g a : Tm} {c : List Ent} (hx : WNF x) (nx : nb x) (hv : WNF v) (hl : lev v = lev x) (h : inC v g x = true)
    (e : stk v = c ++ f :: r) (ha : f.o = some a) : Lt a g ∨ LLt (c ++ [f]) (stk x) := by
  obtain ⟨y, ⟨h1, h2, h3⟩, h4, h5, rfl⟩ := stk_pre (Q := fun y => WNF y ∧ lev y = lev x ∧ inC y g x = true)
    (fun y ⟨h1, h2, h3⟩ ny h0 =>
      have hp := (par_spec h1 ny).resolve_left h0; ⟨hp.1, hp.2.2.1.trans h2, inC_par hx h1 ny h3 h0⟩) ⟨hv, hl, h⟩ e
  have hlt (h : Lt y x) := h5 ▸ stk_lt h1 hx h4.prin nx.prin h2 h
  match y, h4 with
  | .Om _, _ | .Xi _ _, _ => cases ha
  | .Psi π b, _ =>
    have hb : b = a := by cases π <;> exact Option.some.inj ha
    subst hb
    exact (inC_psi_iff.1 h3).elim (fun h => .inr (hlt h)) fun h => .inl h.2.2

/-- `y ∈ C(g, x)` は項目の葉に受け継がれる -/
theorem inC_en {g : Tm} (hG : WNF g) (hx : WNF x) (hy : WNF y) (ny : nb y) (hl : lev y = lev x) (h : inC y g x = true) :
    Al (lev x) (fun u => WNF u → inC u g x = true) (en y).d ∧ ∀ a, (en y).o = some a → Lt a g → inC a g x = true := by
  constructor
  · by_cases k : Lt y x
    · exact (hl ▸ Al.lt hy ny).imp fun u hu hw => inC_of_lt hx hw (transY hw hy hx hu k)
    · refine Al.imp (P := fun u => MahloOCF.inC u g x = true) (Q := fun u => WNF u → MahloOCF.inC u g x = true)
        (fun _ h _ => h) (Al.inC ?_)
      match y, ny with
      | .Om ζ, _ => rwa [inC_om] at h
      | .Xi n d, _ => exact ((inC_xi_iff.1 h).resolve_left k).1
      | .Psi π a, _ =>
        have h1 := ((inC_psi_iff.1 h).resolve_left k).1
        obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, d, rfl⟩ := hy.psi_shape
        · exact inC_zero _ _
        · exact inC_zero _ _
        · refine ((inC_xi_iff.1 h1).resolve_left fun k' => k ?_).1
          exact transY hy hy.psi.piF hx (lt_psi_targetY hy) k'
  · intro a ha hg
    match y, ny with
    | .Om _, _ | .Xi _ _, _ => cases ha
    | .Psi π b, _ =>
      obtain rfl : b = a := by cases π <;> exact Option.some.inj ha
      obtain h | h := inC_psi_iff.1 h
      · have hw := hy.psi
        exact inC_mono b b _ g x hw.Ca (fun v hv k => transY (hw.aF.of_mem_subs hv) hy hx k h)
          fun v hv k => transY (hw.aF.of_mem_subs hv) hw.aF hG k hg
      · exact h.2.1

theorem Ok.par {b s : Nat} (h : Ok b s x) (nx : nb x) : Ok b s (par x) := by
  obtain ⟨r, hr⟩ : ∃ r, x.size = r + 1 := ⟨x.size - 1, by have := Tm.size_pos x; omega⟩
  exact ((Ok.node ⟨h.w, h.b, Nat.le_of_eq hr⟩ nx).2.2).mono (by have := h.s; omega)

theorem LLt_app {c : List Ent} : LLt (c ++ p) (c ++ q) → (∀ e, e ∈ c → eW e) → LLt p q := by
  intro h hc
  induction c with
  | nil => exact h
  | cons e c ih =>
    obtain h | h := h
    · exact (eLt_irrefl h).elim
    · exact ih h.2 fun f hf => hc f (List.mem_cons_of_mem _ hf)

/-- `c ++ [f]` と `c ++ f :: r` の間にある列は `c ++ [f]` を延ばしたもの -/
theorem LLt_between : ∀ {c τ : List Ent}, (∀ e, e ∈ τ → eW e) → (∀ e, e ∈ c ++ [f] → eW e) → LLt (c ++ [f]) τ →
    LLt τ (c ++ f :: r) → ∃ g r', τ = c ++ f :: g :: r'
  | _, [], _, _, h, _ => (LLt_nil h).elim
  | [], g :: τ, h1, h2, h, h' => by
    obtain h | ⟨rfl, h⟩ := h
    · obtain h' | ⟨rfl, h'⟩ := h'
      · exact (eLt_irrefl (h.trans h' (h2 _ List.mem_cons_self) (h1 _ List.mem_cons_self) (h2 _ List.mem_cons_self))).elim
      · exact (eLt_irrefl h).elim
    · cases τ with
      | nil => exact h.elim
      | cons g r' => exact ⟨g, r', rfl⟩
  | e :: c, g :: τ, h1, h2, h, h' => by
    obtain h | ⟨rfl, h⟩ := h
    · obtain h' | ⟨rfl, h'⟩ := h'
      · exact (eLt_irrefl (h.trans h' (h2 _ List.mem_cons_self) (h1 _ List.mem_cons_self) (h2 _ List.mem_cons_self))).elim
      · exact (eLt_irrefl h).elim
    · obtain h' | ⟨_, h'⟩ := h'
      · exact (eLt_irrefl h').elim
      · obtain ⟨g, r', e⟩ := LLt_between (fun e he => h1 e (List.mem_cons_of_mem _ he))
          (fun e he => h2 e (List.mem_cons_of_mem _ he)) h h'
        exact ⟨g, r', congrArg _ e⟩

end MahloOCF
