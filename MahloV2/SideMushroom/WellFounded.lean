/-! SideMushroom の表記系の項・順序・標準形 `isNF`・基本列 `fund` の定義と、標準形の上で `<` が整礎なこと。

体系は独自のもの。整礎性の証明は最大特異集合の方法にあたる。
標準形は条件を一つの再帰関数 `G` で書き、文脈 `Fw` に沿った扱い方をまとめてある。 -/

namespace SideMushroom

/-! ## 定義と順序 -/

inductive T where
| Z
| P (n : Nat) (s1 s2 : T)
deriving DecidableEq

open T

def lt : T → T → Prop
| _, Z => False
| Z, _ => True
| P a b c, P a' b' c' => a < a' ∨ a = a' ∧ (lt b b' ∨ b = b' ∧ lt c c')

instance : LT T := ⟨lt⟩
instance : LE T := ⟨fun s t => s < t ∨ s = t⟩

instance decLt : ∀ s t : T, Decidable (s < t)
| Z, Z | P _ _ _, Z => .isFalse id
| Z, P _ _ _ => .isTrue trivial
| P a b c, P a' b' c' =>
  have := decLt b b'; have := decLt c c'
  inferInstanceAs (Decidable (a < a' ∨ a = a' ∧ (_ ∨ _ ∧ _)))

/-- `Mah l` の上端。 -/
abbrev M (l : Nat) : T := P (l + 1) Z Z

def iter (F : T → T) (s : T) : T → T
| Z => s
| P _ _ t => F (iter F s t)

/-- `dom` の値と、それを引数とする `fund`。`Om l h A E` では `dom` は `P l (h (M l)) Z`、`fund` は `A ∘ E`、
`E` の値は添字が `l` 以下で始まる部分。 -/
inductive D where
| zero
| one (x : T)
| om (f : T → T)
| Mah (l : Nat) (f : T → T)
| Om (l : Nat) (h A E : T → T)

/-- 添字 `a` の節 `g` をかぶせる。 -/
def D.map (a : Nat) (g : T → T) : D → D
| zero => zero
| one x => one (g x)
| om f => om fun t => g (f t)
| Mah l f => Mah l fun t => g (f t)
| Om l h A E => if a = l then Om l h id fun t => g (A (E t)) else Om l h (fun t => g (A t)) E

/-- `b = K (M l)` のとき、`P l (·) Z` と `K` を交互に重ねて `P a b Z` に近づく列。 -/
abbrev D.it (a l : Nat) (K : T → T) : D := om fun t => P a (K (iter (fun w => P l (K w) Z) (P l Z Z) t)) Z

def df : T → D
| Z => .zero
| P a b Z =>
  match df b with
  | .zero => match a with
    | 0 => .one Z
    | l + 1 => .Mah l id
  | .one x => .om (iter (P a x) (P a x Z))
  | .om f => .om fun t => P a (f t) Z
  | .Mah l f => if a < l then .it a l f else if a = l then .Om l f id id else .Mah l fun t => P a (f t) Z
  | .Om l h A E =>
    if a < l then .it a l fun w => A (E (P l (h w) Z))
    else if a = l ∧ b < h (M l) then .om fun t => P a (A (iter (fun w => E (P l (h w) Z)) (E (P l (h Z) Z)) t)) Z
    else (D.Om l h A E).map a (P a · Z)
| P a b c => (df c).map a (P a b)

def fund (s t : T) : T :=
  match df s with
  | .zero => Z
  | .one x => x
  | .om f | .Mah _ f => f t
  | .Om _ _ A E => A (E t)

/-- `t` が `dom s` に入ること。 -/
def Dm (s t : T) : Prop :=
  match df s with
  | .zero => False
  | .one _ | .om _ => True
  | .Mah l _ => t < M l
  | .Om l h _ _ => t < P l (h (M l)) Z

theorem nn {p : Prop} {a b : Nat} (h : a < b) (h' : b ≤ a) : p := absurd h (Nat.not_lt_of_le h')
theorem nq {p : Prop} {a b : Nat} (h : a < b) (h' : b = a) : p := nn h (Nat.le_of_eq h')

namespace T

variable {a a' : Nat} {b c b' c' : T}

theorem not_lt_Z (t : T) : ¬ t < Z := by cases t <;> exact id

theorem Z_le : ∀ t : T, Z ≤ t
| Z => .inr rfl
| P _ _ _ => .inl trivial

theorem lt_P : P a b c < P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := .rfl

theorem irrefl : ∀ t : T, ¬ t < t
| Z => id
| P a b c => by simp [lt_P, irrefl b, irrefl c]

theorem trans : ∀ {s t u : T}, s < t → t < u → s < u
| _, Z, _, h, _ | _, _, Z, _, h => (not_lt_Z _ h).elim
| Z, P _ _ _, P _ _ _, _, _ => trivial
| P _ _ _, P _ _ _, P _ _ _, h, h' => by
  rw [lt_P] at *
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h <;> obtain h' | ⟨rfl, h' | ⟨rfl, h'⟩⟩ := h' <;>
    first | exact .inl (by omega) | simp [*, trans h]

theorem total : ∀ s t : T, s < t ∨ t ≤ s
| Z, Z => .inr (.inr rfl)
| Z, P _ _ _ => .inl trivial
| P _ _ _, Z => .inr (.inl trivial)
| P a b c, P a' b' c' => by
  obtain h | rfl | h := Nat.lt_trichotomy a a' <;> simp [lt_P, LE.le, *]
  obtain h | h | rfl := total b b' <;> simp [*]
  obtain h | h | rfl := total c c' <;> simp [*]

theorem le_lt {s t u : T} (h : s ≤ t) (h' : t < u) : s < u := h.elim (trans · h') (· ▸ h')
theorem lt_le {s t u : T} (h : s < t) (h' : t ≤ u) : s < u := h'.elim (trans h) (· ▸ h)
theorem le_le {s t u : T} (h : s ≤ t) (h' : t ≤ u) : s ≤ u := h'.elim (.inl <| le_lt h ·) (· ▸ h)
theorem absurd_le {p : Prop} {s t : T} (h : s < t) (h' : t ≤ s) : p := (irrefl _ (lt_le h h')).elim
theorem lt_P1 (h : b < b') : P a b c < P a b' c' := .inr ⟨rfl, .inl h⟩
theorem lt_P2 (h : c < c') : P a b c < P a b c' := .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
theorem le_P1 (h : b ≤ b') : P a b Z ≤ P a b' Z := h.imp lt_P1 (congrArg (P a · Z))
theorem le_P2 (h : c ≤ c') : P a b c ≤ P a b c' := h.imp lt_P2 (congrArg _)

theorem le_P : P a b c ≤ P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c ≤ c') := by
  simp only [LE.le, lt_P, T.P.injEq, or_assoc, ← and_or_left]

theorem ge_P (h : a ≤ a') : P a Z Z ≤ P a' b c :=
  le_P.2 ((Nat.lt_or_eq_of_le h).imp id fun h => ⟨h, (Z_le b).imp id (⟨·, Z_le c⟩)⟩)

theorem Z_lt (h : P a Z Z ≤ b) : Z < b := lt_le (t := P a Z Z) trivial h

theorem lt_P1' (h : P a b c < P a b' Z) : b < b' :=
  (h.resolve_left (Nat.lt_irrefl _)).2.resolve_right fun h => not_lt_Z _ h.2

theorem idx_lt (h : P a b c < P a' Z Z) : a < a' :=
  h.resolve_right fun h => h.2.elim (not_lt_Z _) (not_lt_Z _ ·.2)

theorem idx_le (h : P a b c ≤ P a' b' c') : a ≤ a' :=
  (le_P.1 h).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1

theorem P_M {l : Nat} : P a b c < M l ↔ a ≤ l := ⟨fun h => Nat.le_of_lt_succ (idx_lt h), fun h =>
    .inl (Nat.lt_succ_of_le h)⟩

theorem btw1 : ∀ {e}, P a b c ≤ e → e ≤ P a b' c' → ∃ e1 e2, e = P a e1 e2 ∧ b ≤ e1 ∧ e1 ≤ b'
| Z, h, _ => (h.elim id nofun).elim
| P i e1 e2, h, h' => by
  rw [le_P] at h h'
  obtain h | ⟨rfl, h⟩ := h
  · exact absurd h (by omega)
  · exact ⟨e1, e2, rfl, h.imp id And.left, (h'.resolve_left (Nat.lt_irrefl _)).2.imp id And.left⟩

theorem btw2 {e} (h : P a b c ≤ e) (h' : e ≤ P a b c') : ∃ e2, e = P a b e2 ∧ c ≤ e2 ∧ e2 ≤ c' := by
  obtain ⟨_, e2, rfl, h1, h2⟩ := btw1 h h'
  obtain h1 | rfl := h1
  · exact absurd_le h1 h2
  · exact ⟨e2, rfl, by simpa [le_P, irrefl] using h, by simpa [le_P, irrefl] using h'⟩

end T

/-! ## 標準形 -/

/-- `x` の各成分(添字が `m` 以下の部分項で、それより上の節の添字がすべて `m` より大きいもの)についての条件。
`φ` は、成分を `M m` に取り替えた項についての条件を文脈に沿って引き戻したもので、それが成り立つ成分だけを調べる。
成分 `w` は `c` を、`w` の中の成分は `S w` を満たすことを求める。 -/
def G (m : Nat) (β : T → Prop) : (T → Prop) → (T → T → Prop) → (T → Prop) → T → Prop
| _, _, _, Z => True
| c, S, φ, P i x y =>
  (m < i → G m β c S (fun t => φ (P i t Z)) x ∧ G m β c S (fun t => φ (P i x t)) y) ∧
  (i = m → φ (M m) → c (P i x y) ∧ G m β (S (P i x y)) (fun _ => S (P i x y)) β x ∧
    G m β (S (P i x y)) (fun _ => S (P i x y)) (fun _ => True) y)

abbrev Tt {α} : α → Prop := fun _ => True
abbrev H (m : Nat) (β S φ : T → Prop) : T → Prop := G m β S (fun _ => S) φ
abbrev I (m : Nat) (β S : T → Prop) : T → Prop := G m β Tt (fun _ => S) Tt

/-- どの成分 `w` についても、`w` の中の成分がすべて `w` 未満であること。 -/
abbrev J (m : Nat) (β : T → Prop) : T → Prop := G m β Tt (fun w => (· < w)) Tt

def isNF : T → Prop
| Z => True
| P a b c => isNF b ∧ isNF c ∧ c < P a b c ∧ (∀ l, a < l → H l Tt (· < P l b Z) Tt b) ∧ J a (b < ·) b

instance decG {m : Nat} {β : T → Prop} [DecidablePred β] : ∀ x (c : T → Prop) (S : T → T → Prop) (φ : T → Prop)
    [DecidablePred c] [∀ w, DecidablePred (S w)] [DecidablePred φ], Decidable (G m β c S φ x)
| Z, _, _, _, _, _, _ => .isTrue trivial
| P _ x y, _, _, _, _, _, _ =>
  have := decG (m := m) (β := β) x; have := decG (m := m) (β := β) y
  inferInstanceAs (Decidable ((_ → _ ∧ _) ∧ (_ → _ → _ ∧ _ ∧ _)))

def T.size : T → Nat
| Z => 0
| P _ x y => size x + size y + 1

namespace T

def Up (S : T → Prop) : Prop := ∀ s t, s ≤ t → S s → S t
def Dn (S : T → Prop) : Prop := ∀ s t, s ≤ t → S t → S s

/-- `C` は添字が `l` 以上の節を通る文脈で、`x` は `C` に沿って下りると `κ` に着く。
`L` は添字がちょうど `l` の節の、引数の文脈に課す条件(不要なら `Tt`)。 -/
inductive Fw (l : Nat) (L : (T → T) → Prop) : (T → T) → T → T → Prop where
| nil {κ} : Fw l L id κ κ
| c1 {a C x y κ} : l ≤ a → (a = l → L C) → Fw l L C x κ → Fw l L (fun t => P a (C t) Z) (P a x y) κ
| c2 {a b C y κ} : l ≤ a → Fw l L C y κ → Fw l L (fun t => P a b (C t)) (P a b y) κ

variable {m l a : Nat} {β S c k φ : T → Prop} {V V' : T → T → Prop} {L L' : (T → T) → Prop} {x x' κ b X p q : T}
  {C D E : T → T}

theorem Up.top : Up Tt := fun _ _ _ _ => trivial
theorem Dn.top : Dn Tt := fun _ _ _ _ => trivial
theorem Dn.lt (t : T) : Dn (· < t) := fun _ _ => le_lt
theorem Up.gt (s : T) : Up (s < ·) := fun _ _ h h' => lt_le h' h
theorem Up.P1 (hφ : Up φ) : Up fun t => φ (P a t Z) := fun _ _ h => hφ _ _ (le_P1 h)
theorem Up.P2 (hφ : Up φ) : Up fun t => φ (P a b t) := fun _ _ h => hφ _ _ (le_P2 h)

theorem Fw.lt (h : Fw l L C x κ) (hX : κ < X) : x < C X := by
  induction h with
  | nil => exact hX
  | c1 _ _ _ ih => exact lt_P1 (ih hX)
  | c2 _ _ ih => exact lt_P2 (ih hX)

theorem idx_eq : ∀ {ε}, P l Z Z ≤ ε → ε < M l → ∃ x y, ε = P l x y
| Z, h, _ => (h.elim id nofun).elim
| P i x y, h, h' => by
  obtain h | h := le_P.1 h
  · exact nn h (P_M.1 h')
  · exact ⟨x, y, by rw [h.1]⟩

/-- 成分 `κ` 自身での条件。`φ` は `φ (M m)` だけが効く。 -/
theorem G_at (h : κ < M m) :
    G m β c V φ κ ↔ (φ (M m) → (P m Z Z ≤ κ → c κ) ∧ I m β (V κ) κ) := by
  cases κ with
  | Z => exact ⟨fun _ _ => ⟨fun h => (h.elim id nofun).elim, trivial⟩, fun _ => trivial⟩
  | P i =>
    have h' {p : Prop} (h' : m < i) : p := nn h' (P_M.1 h)
    exact ⟨fun g hφ => ⟨fun k => (g.2 (Nat.le_antisymm (P_M.1 h) (idx_le k)) hφ).1, h', fun e _ =>
      ⟨trivial, (g.2 e hφ).2⟩⟩,
      fun g => ⟨h', fun e hφ => ⟨(g hφ).1 (ge_P (Nat.le_of_eq e.symm)), ((g hφ).2.2 e trivial).2⟩⟩⟩

theorem G_iff : G m β c V φ x ↔
    ∀ C κ, Fw (m + 1) Tt C x κ → κ < M m → φ (C (M m)) → G m β c V Tt κ := by
  refine ⟨fun h C κ hF hκ => ?_, fun h => ?_⟩
  · induction hF generalizing φ with
    | nil => exact fun hc => (G_at hκ).2 fun _ => (G_at hκ).1 h hc
    | c1 ha _ _ ih => exact ih (h.1 ha).1 hκ
    | c2 ha _ ih => exact ih (h.1 ha).2 hκ
  · induction x generalizing φ with
    | Z => trivial
    | P i x y ihx ihy =>
      exact ⟨fun hi => ⟨ihx fun C κ hF => h _ κ (.c1 hi (fun _ => trivial) hF), ihy fun C κ hF => h _ κ (.c2 hi hF)⟩,
        fun e k => (h _ _ .nil (P_M.2 (Nat.le_of_eq e)) k).2 e trivial⟩

/-- `φ` は `x` より大きいところでだけ比べればよく、`c`・`S` を比べるときは中の成分の条件を使ってよい。 -/
theorem G_mono {β' : T → Prop} (hβ : ∀ t, β' t → β t) : ∀ {x} {c c' φ φ' : T → Prop} {S S' : T → T → Prop},
    (∀ t, c t → I m β' (S' t) t → c' t) → (∀ w t, S w t → I m β' (S' w) t → S' w t) → (∀ t, x < t → φ' t → φ t) →
    G m β c S φ x → G m β' c' S' φ' x
| Z, _, _, _, _, _, _, _, _, _, _ => trivial
| P _ _ _, _, _, _, _, _, _, hc, hS, hφ, h =>
  ⟨fun hi => (h.1 hi).imp (G_mono hβ hc hS fun _ h => hφ _ (lt_P1 h)) (G_mono hβ hc hS fun _ h => hφ _ (lt_P2 h)),
    fun e k =>
      have h := h.2 e (hφ _ (P_M.2 (Nat.le_of_eq e)) k)
      have h' := h.2.imp (G_mono hβ (hS _) (fun _ => hS _) fun _ _ => hβ _) (G_mono hβ (hS _) (fun _ =>
        hS _) fun _ _ => id)
      ⟨hc _ h.1 ⟨(nq · e), fun _ _ => ⟨trivial, h'⟩⟩, h'⟩⟩

theorem mono_φ {φ' : T → Prop} : (∀ t, x < t → φ' t → φ t) → G m β c V φ x → G m β c V φ' x :=
  G_mono (fun _ => id) (fun _ h _ => h) fun _ _ h _ => h

theorem mono_β {β' : T → Prop} (hβ : ∀ t, β' t → β t) : G m β c V φ x → G m β' c V φ x :=
  G_mono hβ (fun _ h _ => h) (fun _ _ h _ => h) fun _ _ => id

theorem mono_S (hS : ∀ w t, V w t → V' w t) : G m β c V φ x → G m β c V' φ x :=
  G_mono (fun _ => id) (fun _ h _ => h) (fun _ _ h _ => hS _ _ h) fun _ _ => id

theorem triv : ∀ {x}, x < P m Z Z → G m β c V φ x
| Z, _ => trivial
| P _ _ _, h => ⟨(nn · (Nat.le_of_lt (idx_lt h))), fun e => nq (idx_lt h) e.symm⟩

theorem J_P : J l β (P l b Z) ↔ H l β (· < P l b Z) β b :=
  ⟨fun h => (h.2 rfl trivial).2.1, fun h => ⟨(nn · .refl), fun _ _ => ⟨trivial, h, trivial⟩⟩⟩

/-- `x'` は、`x' ≤ e ≤ x` のどの `e` からも性質 `f` を受け継ぐ。 -/
def Tf (f : T → Prop) (x' x : T) : Prop := ∀ e, x' ≤ e → e ≤ x → f e → f x'

/-- 受け継ぎを考える条件の組: 上限 `s` を固定するか、成分自身を上限とするか。 -/
inductive Ad : (T → Prop) → (T → T → Prop) → Prop where
| s (s : T) : Ad (· < s) fun _ => (· < s)
| j : Ad Tt fun w => (· < w)

/-- レベル `m` の条件をすべて受け継ぐこと。 -/
def Q (m : Nat) (β : T → Prop) (x' x : T) : Prop := ∀ ⦃c S⦄, Ad c S → ∀ ⦃φ⦄, Up φ → Tf (G m β c S φ) x' x

/-- 成分どうしでは、中の成分についての条件だけを受け継げばよい。 -/
theorem Q.top [DecidablePred β] (hx : x < M m) (h : ∀ s, x' ≤ s → Tf (I m β (· < s)) x' x) : Q m β x' x := by
  intro c S k φ _ e h1 h2 g
  have he := le_lt h2 hx
  refine (G_at (le_lt h1 he)).2 fun hφ => ?_
  have ⟨g1, g2⟩ := (G_at he).1 g hφ
  obtain h0 | h0 := total e (P m Z Z)
  · exact ⟨absurd_le (le_lt h1 h0), triv (le_lt h1 h0)⟩
  obtain s | _ := k
  · have h0 := le_lt h1 (g1 h0)
    exact ⟨fun _ => h0, h s (.inl h0) e h1 h2 g2⟩
  exact ⟨fun _ => trivial, Decidable.byContradiction fun hR => hR <| G_mono (fun _ => id) (fun _ h _ => h)
    (fun _ t ht hI => (total t x').resolve_right fun hk => hR (h _ (.inr rfl) t hk (.inl (lt_le ht h2)) hI))
    (fun _ _ => id) (h e h1 e h1 h2 g2)⟩

theorem Q.triv (h : x' < P m Z Z) : Q m β x' x := fun _ _ _ _ _ _ _ _ _ => T.triv h

theorem Q.c1 [DecidablePred β] (h : m < a → Q m β x' x)
    (h' : a = m → ∀ s, P a x' Z ≤ s → Tf (H m β (· < s) β) x' x) : Q m β (P a x' Z) (P a x Z) := by
  obtain hm | hm := Nat.lt_or_ge m a
  · intro _ _ k _ hφ _ h1 h2 g
    obtain ⟨e1, _, rfl, h3, h4⟩ := btw1 h1 h2
    exact ⟨fun hi => ⟨h hm k hφ.P1 e1 h3 h4 (g.1 hi).1, trivial⟩, (nq hm ·)⟩
  · refine .top (P_M.2 hm) fun s hs _ h1 h2 g => ?_
    obtain ⟨e1, _, rfl, h3, h4⟩ := btw1 h1 h2
    exact ⟨(nn · hm), fun e _ => ⟨trivial, h' e s hs e1 h3 h4 (g.2 e trivial).2.1, trivial⟩⟩

/-- 文脈 `C` 自身に沿う道。 -/
abbrev Cx (l : Nat) (L : (T → T) → Prop) (C : T → T) : Prop := ∀ X, Fw l L C (C X) X

theorem Fw.at (h : Fw l L C p q) : Cx l L C := fun X => by
  induction h with
  | nil => exact .nil
  | c1 h h' _ ih => exact .c1 h h' ih
  | c2 h _ ih => exact .c2 h ih

theorem Cx.mono (h : Cx l L C) (hx : x' < x) : C x' < C x := (h x').lt hx

theorem Q.cx [DecidablePred β] (hC : Fw l L C p q) (hβ : Up β) (h : Q m β x' x) : Q m β (C x') (C x) := by
  induction hC with
  | nil => exact h
  | c1 _ _ _ ih => exact .c1 (fun _ => ih) fun _ s _ => ih (.s s) hβ
  | @c2 a _ _ _ _ _ _ ih =>
    obtain hm | hm := Nat.lt_or_ge m a
    · intro _ _ k _ hφ _ h1 h2 g
      obtain ⟨e2, rfl, h3, h4⟩ := btw2 h1 h2
      exact ⟨fun hi => (g.1 hi).imp id (ih k hφ.P2 e2 h3 h4), (nq hm ·)⟩
    · refine .top (P_M.2 hm) fun s _ _ h1 h2 g => ?_
      obtain ⟨e2, rfl, h3, h4⟩ := btw2 h1 h2
      exact ⟨(nn · hm), fun e _ => (g.2 e trivial).imp id (.imp id (ih (.s s) .top e2 h3 h4))⟩

theorem Fw.size_le (h : Fw l L C x κ) : size κ ≤ size x := by
  induction h with
  | nil => exact .refl
  | c1 _ _ _ ih | c2 _ _ ih => exact Nat.le_trans ih (by simp only [size]; omega)

theorem Fw.nf (h : Fw l L C x κ) : isNF x → isNF κ := by
  induction h with
  | nil => exact id
  | c1 _ _ _ ih => exact fun h => ih h.1
  | c2 _ _ ih => exact fun h => ih h.2.1

theorem Fw.low (h : Fw (l + 1) L C x κ) : Fw l L' C x κ := by
  induction h with
  | nil => exact .nil
  | c1 h _ _ ih => exact .c1 (Nat.le_of_lt h) (nq h) ih
  | c2 h _ ih => exact .c2 (Nat.le_of_lt h) ih

/-- 文脈をつなぐ。 -/
theorem Fw.join (hC : Fw l L C x κ) (hL : ∀ C, L C → L' fun t => C (E t)) (hE : Fw l L' E κ X) :
    Fw l L' (fun t => C (E t)) x X := by
  induction hC with
  | nil => exact hE
  | c1 ha h _ ih => exact .c1 ha (hL _ <| h ·) (ih hE)
  | c2 ha _ ih => exact .c2 ha (ih hE)

/-- 文脈 `C` に沿って下りた先 `κ` も、`C (M l)` で条件が効くなら `x` の条件を受け継ぐ。 -/
theorem Fw.path (hF : Fw l L C x κ) (hβ : Up β) (hL : ∀ C, L C → β (C (M l))) (hκ : κ < M l) :
    ∀ {φ}, Up φ → φ (C (M l)) → H l β S φ x → H l β S Tt κ := by
  induction hF with
  | nil => exact fun _ h g => (G_at hκ).2 fun _ => (G_at hκ).1 g h
  | c1 ha hLa _ ih =>
    exact fun hφ hM g => (Nat.lt_or_eq_of_le ha).elim (fun h => ih hκ hφ.P1 hM (g.1 h).1) fun h =>
      ih hκ hβ (hL _ (hLa h.symm)) (g.2 h.symm (hφ _ _ (.inl (P_M.2 (Nat.le_of_eq h.symm))) hM)).2.1
  | c2 ha _ ih =>
    exact fun hφ hM g => (Nat.lt_or_eq_of_le ha).elim (fun h => ih hκ hφ.P2 hM (g.1 h).2) fun h =>
      ih hκ .top trivial (g.2 h.symm (hφ _ _ (.inl (P_M.2 (Nat.le_of_eq h.symm))) hM)).2.2

theorem J_leaf (h : J m β x) (hF : Fw (m + 1) Tt C x κ) (hκ : κ < M m) : H m β (· ≤ κ) Tt κ :=
  (G_at hκ).2 fun _ => ⟨fun _ => .inr rfl, mono_S (fun _ _ => .inl)
    ((G_at hκ).1 (G_iff.1 h _ _ hF hκ trivial) trivial).2⟩

end T

/-! ## 整礎性 -/

namespace T

/-- 上限を並べたパラメータ。 -/
abbrev Ix := Nat → T

def le (i j : Ix) : Prop := ∀ n, i n ≤ j n

abbrev Fd := Ix → T → Prop

variable {X Y : Fd} {i j k : Ix} {x y r : T}

theorem le.refl (i : Ix) : le i i := fun _ => .inr rfl

theorem le.trans (h : le i j) (h' : le j k) : le i k := fun n => le_le (h n) (h' n)

/-- `X` の中を下る列についての到達可能性。 -/
inductive At (X : Fd) : Ix → T → Prop where
| intro {i : Ix} {x : T} : (∀ j y, le j i → X j y → y < x → At X j y) → At X i x

def WF (X : Fd) : Prop := ∀ i x, At X i x

theorem At.sub (a : At X i x) (f : ∀ j y, le j i → y < x → Y j y → X j y) : At Y i x := by
  induction a with
  | intro _ ih =>
    exact .intro fun j y h d l => ih j y h (f j y h l d) l fun _ _ h' l' => f _ _ (h'.trans h) (T.trans l' l)

theorem WF.union (h : WF X) (k : WF Y) : WF fun i t => X i t ∨ Y i t := by
  intro i x
  induction h i x with
  | @intro i x _ ih =>
    suffices H : ∀ j y, At Y j y → le j i → y ≤ x → At (fun j t => X j t ∨ Y j t) j y from H i x (k i x) (.refl i)
      (.inr rfl)
    intro j y a
    induction a with
    | intro _ iz =>
      exact fun h' l' => .intro fun l z hl d lz => d.elim
        (ih l z (hl.trans h') · (lt_le lz l')) (iz l z hl · lz (hl.trans h') (.inl (lt_le lz l')))

/-- `F P i x` が `x` 未満の `P` だけで決まること。このとき不動点が選択なしに作れる。 -/
def Loc (F : Fd → Fd) : Prop := ∀ P Q i x, (∀ j y, le j i → y < x → (P j y ↔ Q j y)) → F P i x → F Q i x

def Cert (F : Fd → Fd) (i : Ix) (x : T) : Prop :=
  ∃ P, WF P ∧ (∀ j y, le j i → y < x → (P j y ↔ F P j y)) ∧ F P i x

variable {F : Fd → Fd}

theorem Loc.eq (l : Loc F) (h : WF X) (p : ∀ j y, le j i → y < x → (X j y ↔ F X j y)) (ji : le j i) (yx : y < x) :
    X j y ↔ Cert F j y := by
  constructor
  · exact fun d => ⟨X, h, fun _ _ kj zy => p _ _ (kj.trans ji) (T.trans zy yx), (p _ _ ji yx).1 d⟩
  rintro ⟨Y, k, q, d⟩
  refine (p _ _ ji yx).2 (l Y X j y (fun m z => ?_) d)
  induction h.union k m z with
  | @intro m z _ ih =>
    intro mj zy
    have e a w am wz : Y a w ↔ X a w :=
      have e d := ih a w am d wz (am.trans mj) (T.trans wz zy)
      ⟨fun u => (e (.inr u)).1 u, fun v => (e (.inl v)).2 v⟩
    rw [p m z (mj.trans ji) (T.trans zy yx), q m z mj zy]
    exact ⟨l _ _ _ _ e, l _ _ _ _ fun a w am wz => (e a w am wz).symm⟩

theorem Loc.wf (l : Loc F) : WF (Cert F) := fun _ _ => .intro fun j y _ ⟨_, h, p, _⟩ _ =>
  (h j y).sub fun _ _ kj zy => (l.eq h p kj zy).2

theorem Loc.out (l : Loc F) : Cert F i x → F (Cert F) i x :=
  fun ⟨u, h, p, e⟩ => l u _ i x (fun _ _ => l.eq h p) e

theorem Loc.cert (l : Loc F) (a : At (F (Cert F)) i x) : F (Cert F) i x → Cert F i x := by
  induction a with
  | intro _ ih => exact fun d => ⟨_, l.wf, fun j y h yx => ⟨l.out, fun e => ih j y h e yx e⟩, d⟩

variable (B : T → Prop) (n : Nat)

/-- レベル `n` 未満の成分がすべて `S` に入ること。 -/
def Leaves (S : T → Prop) (t : T) : Prop := ∀ {C w}, Fw n Tt C t w → w < P n Z Z → S w

def Param (X : Fd) (i : Ix) (t : T) : Prop :=
  isNF t ∧ B t ∧ (∀ k, n ≤ k → H k Tt (· < P k t Z) Tt t) ∧ Leaves n (X i) t

/-- `B` の範囲での、レベル `n` の整礎性。 -/
def Uniform : Prop := ∀ X, WF X → WF (Param B n X)

/-- 木を認証済みの項 `S` で打ち切る。引数は `B` の範囲に限り、検査 `K` は展開した節だけに課す。 -/
inductive Tree (S K : T → Prop) : T → Prop where
| stop {t} : S t → Tree S K t
| node {b c} : isNF (P n b c) → B b → K (P n b c) → Leaves (n + 1) (Tree S K) b → Tree S K c →
    Tree S K (P n b c)

abbrev Test (C : Fd) (i : Ix) (w : T) : Prop := Tree B n (C i) (· ≤ w) w

def cut (C : Fd) (r : T) : Fd := fun j z => C j z ∧ z < r

abbrev Cover (C : Fd) (r : T) (i : Ix) : T → Prop :=
  Tree B n (cut C r i) (At (Test B n (cut C r)) i)

abbrev Cf (X C : Fd) : Fd := fun i r => r < P n Z Z ∧ X i r ∨ Cover B n C r i r

abbrev Cn (X : Fd) : Fd := Cert (Cf B n X)

/-- 上限をパラメータに加えた集合。 -/
def Input (X : Fd) : Fd := fun p w => Cn B n X (p ∘ .succ) w ∨
  Test B n (cut (Cn B n X) (p 0)) (p ∘ .succ) w ∧ At (Test B n (cut (Cn B n X) (p 0))) (p ∘ .succ) w

/-- 同じレベルの和。各項の引数の葉だけを、その項を上限として検査する。 -/
inductive Stage (X : Fd) (i : Ix) : T → Prop where
| base {t} : t < P n Z Z → X i t → Stage X i t
| node {b c} : isNF (P n b c) → B b → Leaves (n + 1) (Cover B n (Cn B n X) (P n b c) i) b → Stage X i c →
    Stage X i (P n b c)

variable {B n} {C D : Fd} {S K S' K' : T → Prop}

theorem Tree.map (h : Tree B n S K x) (s : ∀ t, S t → Tree B n S' K' t) (k : ∀ t, K t → K' t) :
    Tree B n S' K' x := by
  induction h with
  | stop d => exact s _ d
  | node d a ck _ _ il ic => exact .node d a (k _ ck) il ic

theorem At.test (a : At (Test B n C) i x) (f : ∀ j, le j i → ∀ t, D j t → C j t) : At (Test B n D) i x :=
  a.sub fun j _ h _ t => Tree.map t (fun _ d => .stop (f j h _ d)) fun _ => id

theorem loc : Loc (Cf B n X) := fun _ _ i _ e => .imp id fun h =>
  h.map (fun z a => .stop ⟨(e i z (.refl i) a.2).1 a.1, a.2⟩) fun _ a =>
    a.test fun k ki w b => ⟨(e k w ki b.2).2 b.1, b.2⟩

/-- 上限 `r` を下げたら、`r` 未満でなくなった停止点を再展開する。 -/
theorem expand (hr : P n Z Z ≤ r) (d : Cn B n X i x) : Cover B n (Cn B n X) r i x := by
  induction loc.wf (F := Cf B n X) i x with
  | @intro j y _ ih =>
    obtain yr | ry := total y r
    · exact .stop ⟨d, yr⟩
    · exact (loc.out d).elim (fun e => absurd_le (lt_le e.1 hr) ry) fun d =>
        d.map (fun w e => ih j w (.refl j) e.1 e.2 e.1) fun _ a => a.test fun _ _ _ z => ⟨z.1, lt_le z.2 ry⟩

theorem chosen (h : Cover B n (Cn B n X) r i x) (le : x ≤ r) : Cf B n X (Cn B n X) i x :=
  match h with
  | .stop a => loc.out a.1
  | h@(.node ..) => .inr (h.map (fun _ z => expand (ge_P .refl) z.1) fun _ a =>
      a.test fun _ _ _ z => ⟨z.1, lt_le z.2 le⟩)

theorem input_wf : WF (Input B n X) := by
  have lift (Y : Fd) i w (a : At Y i w) : ∀ p, i = p ∘ .succ → At (fun p t => Y (p ∘ .succ) t) p w := by
    induction a with
    | intro _ ih => exact fun p e => .intro fun q t h d l => ih _ _ (e ▸ fun n => h (n + 1)) d l q rfl
  refine WF.union (X := fun p t => Cn B n X (p ∘ .succ) t) (fun p t => lift _ _ _ (loc.wf _ t) p rfl) ?_
  exact fun p w => .intro fun q t _ ⟨_, a⟩ _ => (lift _ _ _ a q rfl).sub fun _ _ h _ d =>
    Tree.map d.1 (fun _ z => .stop ⟨z.1, lt_le z.2 (h 0)⟩) fun _ => id

theorem stage : ∀ {x}, Cf B n X (Cn B n X) i x → Stage B n X i x
| _, .inl ⟨l, a⟩ => .base l a
| _, .inr (.stop a) => (irrefl _ a.2).elim
| P _ _ _, .inr (.node hs hu _ hl hc) => .node hs hu hl (stage (chosen hc (.inl hs.2.2.1)))

theorem certify (a : At (Stage B n X) i x) (d : Cf B n X (Cn B n X) i x) : Cn B n X i x :=
  loc.cert (a.sub fun _ _ _ _ => stage) d

theorem base_at (h : WF X) (l : x < P n Z Z) : At (Stage B n X) i x :=
  (h i x).sub fun _ _ _ yx d => by
    cases d with
    | base _ e => exact e
    | node => exact nn (idx_lt (T.trans yx l)) .refl
/-- `x` の添字はすべて `top x` 未満。 -/
def top : T → Nat
| Z => 0
| P a b c => max (a + 1) (max (top b) (top c))

theorem top_lt {n} : ∀ {x}, top x ≤ n → x < P n Z Z
| Z, _ => trivial
| P _ _ _, h => .inl (Nat.le_trans (Nat.le_max_left _ _) h)

/-- 標準形の条件から、展開した節はすべて上限 `w` 以下になる。 -/
theorem conv {b w : T} {N} (hS : ∀ k s, size (P n k s) ≤ N → k < b → Tree B n S K (P n k s) → S (P n k s))
    (d : Tree B n S K x) : size x ≤ N → H n (b < ·) (· ≤ w) Tt x → Tree B n S (· ≤ w) x := by
  induction d with
  | stop a => exact fun _ _ => .stop a
  | @node k s hs ha ck hl ht il it =>
    intro hN hG
    have ⟨h1, h2, h3⟩ := hG.2 rfl trivial
    obtain h | h := total k b
    · exact .stop (hS k s hN h (.node hs ha ck hl ht))
    · simp only [size] at hN
      exact .node hs ha h1 (fun hF hκ => il hF hκ (by have := hF.size_le; omega)
        (G_iff.1 h2 _ _ hF hκ (le_lt h (hF.lt hκ)))) (it (by omega) h3)

def cons (r : T) (i : Ix) : Ix
| 0 => r
| n + 1 => i n

/-- 引数の上限、部分項の大きさ、同じ引数をもつ項の末尾の順に帰納する。 -/
theorem stage_wf (hU : Uniform B (n + 1)) (h : WF X) : WF (Stage B n X) := by
  suffices ∀ p b i t, le i (p ∘ .succ) → Stage B n X i t → t ≤ p 0 → t < P n b Z → At (Stage B n X) i t from
    fun i x => .intro fun j y _ d _ => by
      cases d with
      | base l => exact base_at h l
      | @node u v hs a hl hv =>
        exact this (cons (P n u v) j) _ j _ (.refl j) (.node hs a hl hv) (.inr rfl) (lt_P1 (top_lt .refl))
  intro p b
  induction hU _ input_wf p b with
  | @intro p b _ ih =>
    intro i t ip
    induction t using WellFounded.induction (measure size).wf with
    | h t it =>
      intro d tr lt
      cases d with
      | base l => exact base_at h l
      | @node u v hs ha hl hv =>
        have ub := lt_P1' lt
        have arg : Param B (n + 1) (Input B n X) (cons (P n u v) i) u := by
          refine ⟨hs.1, ha, hs.2.2.2.1, fun hF hw => ?_⟩
          have d := hl hF hw
          cases d with
          | stop e => exact .inl e.1
          | node hs' ha' e hl' hc' =>
            refine .inr ⟨conv (b := u) ?_ (.node hs' ha' e hl' hc') .refl (J_leaf hs.2.2.2.2 hF hw), e⟩
            intro k s hN hk d
            have l : P n k s < P n u v := lt_P1 hk
            have e := chosen d (.inl l)
            have := hF.size_le
            exact ⟨certify (it _ (show size _ < size _ by simp only [size] at *; omega) (stage e)
              (.inl (lt_le l tr)) (T.trans l lt)) e, l⟩
        have av := it v (show size _ < size _ by simp only [size]; omega) hv (.inl (lt_le hs.2.2.1 tr))
          (T.trans hs.2.2.1 lt)
        suffices H : ∀ j z, At (Stage B n X) j z → le j i → At (Stage B n X) j (P n u z) from H i v av (.refl i)
        intro j z a
        induction a with
        | @intro j z _ iz =>
          refine fun ji => .intro fun k y kj dy yz => ?_
          have ki := kj.trans ji
          cases dy with
          | base l => exact base_at h l
          | @node a c s e l t =>
            obtain f | ⟨_, f | ⟨rfl, f⟩⟩ := lt_P.1 yz
            · exact nn f .refl
            · exact ih _ u (fun | 0 => tr | m + 1 => ip m) arg ub k _ ki (.node s e l t) (.inl (lt_P1 f)) (lt_P1 f)
            · exact iz k c kj t f ki

/-- `Stage` 上の帰納法で、上限なしの停止点を許した `Test` にも整礎性を移す。 -/
theorem test_wf (hU : Uniform B (n + 1)) (h : WF X) : WF (Test B n (Cn B n X)) := by
  have wf := stage_wf hU h
  intro i x
  induction wf i x with
  | @intro i x _ ih =>
    refine .intro fun j y ji d lt => ?_
    suffices ∀ t, Tree B n (Cn B n X j) (· ≤ y) t → Stage B n X j t ∧ Cn B n X j t from ih j y ji (this _ d).1 lt
    intro t ht
    induction ht with
    | stop e => exact ⟨stage (loc.out e), e⟩
    | @node b c hs hu le _ _ il ic =>
      have hl : Leaves (n + 1) (Cover B n (Cn B n X) (P n b c) j) b := fun hF hw => expand (ge_P .refl) (il hF hw).2
      have db := Stage.node hs hu hl ic.1
      exact ⟨db, certify (wf _ _) (.inr (.node hs hu ((ih j _ ji db (le_lt le lt)).test fun _ _ _ z => z.1) hl
        (expand (ge_P .refl) ic.2)))⟩

/-- レベル `n` の項の認証を得る。 -/
theorem collect (hU : Uniform B (n + 1)) (h : WF X) : ∀ N {y}, size y < N → isNF y → y < M n →
    (∀ {C w}, Fw n Tt C y w → (w < P n Z Z → X i w) ∧ ∀ u v, w = P n u v → B u) → Cn B n X i y
| 0, _, h, _, _, _ => nomatch h
| N + 1, y, hs, hN, hy, hl => by
  apply certify (stage_wf hU h i y)
  obtain h1 | h1 := total y (P n Z Z)
  · exact .inl ⟨h1, (hl .nil).1 h1⟩
  obtain ⟨b, c, rfl⟩ := idx_eq h1 hy
  simp only [size] at hs
  refine .inr (.node hN ((hl .nil).2 _ _ rfl) ((test_wf hU h i _).test fun _ _ _ z => z.1)
    (fun hF hw => expand h1 (collect hU h N (by have := hF.size_le; omega) (hF.nf hN.1) hw
      fun hD => hl (.c1 .refl (fun _ => trivial) (hF.low.join (L := Tt) (fun _ _ => trivial) hD))))
    (expand h1 (collect hU h N (by omega) hN.2.1 (T.trans hN.2.2.1 hy) fun hD => hl (.c2 .refl hD))))

/-- 高いレベルから降りる。 -/
theorem Uniform.down (hB : Dn B) (hU : Uniform B (n + 1)) : Uniform B n := fun X h i x =>
  (hU _ (loc (X := X)).wf i x).sub fun j y _ _ d => ⟨d.1, d.2.1, fun k hk => d.2.2.1 k (Nat.le_of_succ_le hk),
    fun r l => collect hU h _ .refl (r.nf d.1) l fun hD => by
      have hD := r.low.join (L := Tt) (fun _ _ => trivial) hD
      refine ⟨d.2.2.2 hD, fun u v e => ?_⟩
      subst e
      have h1 := hD.path .top (fun _ _ => trivial) (.inl .refl) .top trivial (d.2.2.1 n .refl)
      exact hB _ _ (.inl (lt_P1' (h1.2 rfl trivial).1)) d.2.1⟩

theorem uniform : Uniform Tt n := by
  have H : ∀ k n, Uniform (· < P (k + n) Z Z) n := fun k => by
    induction k with
    | zero => exact fun n X h i x => (h i x).sub fun _ _ _ _ d => d.2.2.2 .nil (Nat.zero_add n ▸ d.2.1)
    | succ k ih => exact fun n => .down (.lt _) (Nat.succ_add_eq_add_succ k n ▸ ih (n + 1))
  exact fun X h i x => (H (top x) n X h i x).sub fun _ _ _ l d =>
    ⟨d.1, T.trans l (top_lt (Nat.le_add_right ..)), d.2.2⟩

theorem nf_wf : WellFounded fun y x => isNF y ∧ y < x := by
  have H : ∀ n, WF fun _ s => isNF s ∧ s < P n Z Z := by
    intro n
    induction n with
    | zero => exact fun _ _ => .intro fun _ y _ h _ => match y, h.2 with
      | Z, _ => .intro fun _ _ _ _ h => (not_lt_Z _ h).elim
      | P _ _ _, h => nomatch idx_lt h
    | succ n ih =>
      exact fun i t => (loc.wf i t).sub fun _ _ _ _ d =>
        collect uniform ih _ .refl d.1 d.2 fun e => ⟨(⟨e.nf d.1, ·⟩), fun _ _ _ => trivial⟩
  suffices H' : ∀ i x, At (fun _ => isNF) i x → Acc _ x from ⟨fun x => H' (fun _ => Z) x <|
    (H (top x) _ x).sub fun _ _ _ lt d => ⟨d, T.trans lt (top_lt .refl)⟩⟩
  intro i x a
  induction a with
  | intro _ ih => exact ⟨_, fun y h => ih _ y (.refl _) h.1 h.2⟩

end T

#print axioms T.nf_wf

end SideMushroom
