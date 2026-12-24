#!/usr/bin/env bash
D="$HOME/.euclid/pooled"; F="$D/PooledTesting.lean"; mkdir -p "$D"
[ -f "$F" ] && cp "$F" "$F.$(date +%Y%m%d-%H%M%S).bak"
cat > "$F" <<'EOF'
import Mathlib

/-!
# When is pooled testing useless?  A pair rule for linked infections

A state is the set `x : Finset α` of infected people, and `μ` is any joint law of the infections.
Main results:
* `saving_bound`        : no correct strategy saves more than the total pair loss.
* `pooling_useless_iff` : one-by-one testing is optimal iff the pair rule holds.
* `exchangeable_rule`   : for symmetric laws the rule is `w m ≤ w (m+1) + w (m+2)`.
* `ungar_cutoff`        : for equal independent risks the rule is `q ^ 2 ≤ p` (Ungar 1960).
-/

namespace PooledTesting

open Finset

/-! ## 1. The setting -/

/-- `stop g` announces that exactly the people in `g` are infected.  `test S neg pos` tests the
pool `S` and continues with `neg` or `pos`. -/
inductive Strategy (α : Type) where
  | stop (guess : Finset α) : Strategy α
  | test (pool : Finset α) (neg pos : Strategy α) : Strategy α

/-- Strategies that only test one person at a time. -/
inductive Ask (α : Type) where
  | done (guess : Finset α) : Ask α
  | ask (i : α) (neg pos : Ask α) : Ask α

section Basic

variable {α : Type} [DecidableEq α]

/-- The announced set when `x` is the infected set. -/
def Strategy.run : Strategy α → Finset α → Finset α
  | .stop g, _ => g
  | .test S n p, x => if Disjoint S x then n.run x else p.run x

/-- The number of tests used when `x` is the infected set. -/
def Strategy.cost : Strategy α → Finset α → ℕ
  | .stop _, _ => 0
  | .test S n p, x => 1 + (if Disjoint S x then n.cost x else p.cost x)

/-- A correct strategy names the infected set exactly, whatever it is. -/
def Strategy.Correct (T : Strategy α) : Prop := ∀ x, T.run x = x

theorem Strategy.run_stop (g x : Finset α) : (Strategy.stop g).run x = g := rfl

theorem Strategy.cost_stop (g x : Finset α) : (Strategy.stop g).cost x = 0 := rfl

theorem Strategy.run_neg {S x : Finset α} {n p : Strategy α} (h : Disjoint S x) :
    (Strategy.test S n p).run x = n.run x := by
  simp only [Strategy.run]
  exact if_pos h

theorem Strategy.run_pos {S x : Finset α} {n p : Strategy α} (h : ¬ Disjoint S x) :
    (Strategy.test S n p).run x = p.run x := by
  simp only [Strategy.run]
  exact if_neg h

theorem Strategy.cost_neg {S x : Finset α} {n p : Strategy α} (h : Disjoint S x) :
    (Strategy.test S n p).cost x = 1 + n.cost x := by
  simp only [Strategy.cost]
  rw [if_pos h]

theorem Strategy.cost_pos {S x : Finset α} {n p : Strategy α} (h : ¬ Disjoint S x) :
    (Strategy.test S n p).cost x = 1 + p.cost x := by
  simp only [Strategy.cost]
  rw [if_neg h]

/-! ## 2. One-person tests -/

def Ask.run : Ask α → Finset α → Finset α
  | .done g, _ => g
  | .ask i n p, x => if i ∈ x then p.run x else n.run x

def Ask.cost : Ask α → Finset α → ℕ
  | .done _, _ => 0
  | .ask i n p, x => 1 + (if i ∈ x then p.cost x else n.cost x)

/-- The people tested on the path of `x`. -/
def Ask.items : Ask α → Finset α → Finset α
  | .done _, _ => ∅
  | .ask i n p, x => insert i (if i ∈ x then p.items x else n.items x)

theorem Ask.run_pos {i : α} {n p : Ask α} {x : Finset α} (h : i ∈ x) :
    (Ask.ask i n p).run x = p.run x := by
  simp only [Ask.run]
  exact if_pos h

theorem Ask.run_neg {i : α} {n p : Ask α} {x : Finset α} (h : i ∉ x) :
    (Ask.ask i n p).run x = n.run x := by
  simp only [Ask.run]
  exact if_neg h

theorem Ask.cost_pos {i : α} {n p : Ask α} {x : Finset α} (h : i ∈ x) :
    (Ask.ask i n p).cost x = 1 + p.cost x := by
  simp only [Ask.cost]
  rw [if_pos h]

theorem Ask.cost_neg {i : α} {n p : Ask α} {x : Finset α} (h : i ∉ x) :
    (Ask.ask i n p).cost x = 1 + n.cost x := by
  simp only [Ask.cost]
  rw [if_neg h]

theorem Ask.items_pos {i : α} {n p : Ask α} {x : Finset α} (h : i ∈ x) :
    (Ask.ask i n p).items x = insert i (p.items x) := by
  simp only [Ask.items]
  rw [if_pos h]

theorem Ask.items_neg {i : α} {n p : Ask α} {x : Finset α} (h : i ∉ x) :
    (Ask.ask i n p).items x = insert i (n.items x) := by
  simp only [Ask.items]
  rw [if_neg h]

theorem Ask.self_mem_items (i : α) (n p : Ask α) (x : Finset α) :
    i ∈ (Ask.ask i n p).items x := by
  by_cases h : i ∈ x
  · rw [Ask.items_pos h]; exact Finset.mem_insert_self _ _
  · rw [Ask.items_neg h]; exact Finset.mem_insert_self _ _

theorem Ask.card_items_le (x : Finset α) : ∀ U : Ask α, (U.items x).card ≤ U.cost x := by
  intro U
  induction U with
  | done g => exact le_of_eq (Finset.card_empty)
  | ask i n p ihn ihp =>
    by_cases h : i ∈ x
    · rw [Ask.items_pos h, Ask.cost_pos h]
      have := Finset.card_insert_le i (p.items x)
      omega
    · rw [Ask.items_neg h, Ask.cost_neg h]
      have := Finset.card_insert_le i (n.items x)
      omega

theorem Ask.run_congr (x y : Finset α) : ∀ U : Ask α,
    (∀ j, j ∈ U.items x → (j ∈ x ↔ j ∈ y)) → U.run x = U.run y := by
  intro U
  induction U with
  | done g => intro _; rfl
  | ask i n p ihn ihp =>
    intro h
    have hi : i ∈ x ↔ i ∈ y := h i (Ask.self_mem_items i n p x)
    by_cases hx : i ∈ x
    · have hy : i ∈ y := hi.mp hx
      rw [Ask.run_pos hx, Ask.run_pos hy]
      refine ihp fun j hj => h j ?_
      rw [Ask.items_pos hx]
      exact Finset.mem_insert_of_mem hj
    · have hy : i ∉ y := fun q => hx (hi.mpr q)
      rw [Ask.run_neg hx, Ask.run_neg hy]
      refine ihn fun j hj => h j ?_
      rw [Ask.items_neg hx]
      exact Finset.mem_insert_of_mem hj

/-- If changing the status of `i` gives another state that is handled correctly, then `i` is
tested. -/
theorem Ask.mem_items_of_flip (U : Ask α) (x y : Finset α) (i : α) (hx : U.run x = x)
    (hy : U.run y = y) (hne : x ≠ y) (h : ∀ j, j ≠ i → (j ∈ x ↔ j ∈ y)) :
    i ∈ U.items x := by
  by_contra hi
  have key : U.run x = U.run y := by
    refine Ask.run_congr x y U fun j hj => h j ?_
    intro e
    apply hi
    rw [← e]
    exact hj
  exact hne (hx.symm.trans (key.trans hy))

/-- Two paths whose states differ only at `i` and `i'` agree up to the first test of `i` or `i'`. -/
theorem Ask.exchange (x y : Finset α) (i i' : α)
    (h : ∀ j, j ≠ i → j ≠ i' → (j ∈ x ↔ j ∈ y)) :
    ∀ U : Ask α, i ∉ U.items x → i' ∉ U.items y → i' ∉ U.items x := by
  intro U
  induction U with
  | done g => intro _ _ q; exact absurd q (Finset.notMem_empty_aux i')
  | ask k n p ihn ihp =>
    intro hi hi'
    have hki : k ≠ i := by
      intro e
      apply hi
      rw [← e]
      exact Ask.self_mem_items k n p x
    have hki' : k ≠ i' := by
      intro e
      apply hi'
      rw [← e]
      exact Ask.self_mem_items k n p y
    have hk : k ∈ x ↔ k ∈ y := h k hki hki'
    by_cases hx : k ∈ x
    · have hy : k ∈ y := hk.mp hx
      rw [Ask.items_pos hx] at hi ⊢
      rw [Ask.items_pos hy] at hi'
      intro q
      rcases Finset.mem_insert.mp q with e | q
      · exact hki' e.symm
      · exact ihp (fun r => hi (Finset.mem_insert_of_mem r))
          (fun r => hi' (Finset.mem_insert_of_mem r)) q
    · have hy : k ∉ y := fun q => hx (hk.mpr q)
      rw [Ask.items_neg hx] at hi ⊢
      rw [Ask.items_neg hy] at hi'
      intro q
      rcases Finset.mem_insert.mp q with e | q
      · exact hki' e.symm
      · exact ihn (fun r => hi (Finset.mem_insert_of_mem r))
          (fun r => hi' (Finset.mem_insert_of_mem r)) q

/-- Leave out every test of `a`, whose result is known to be `b`. -/
def Ask.fix (a : α) (b : Bool) : Ask α → Ask α
  | .done g => .done g
  | .ask i n p =>
    if i = a then (if b = true then Ask.fix a b p else Ask.fix a b n)
    else .ask i (Ask.fix a b n) (Ask.fix a b p)

theorem Ask.fix_true (a : α) (n p : Ask α) :
    Ask.fix a true (Ask.ask a n p) = Ask.fix a true p := by
  simp [Ask.fix]

theorem Ask.fix_false (a : α) (n p : Ask α) :
    Ask.fix a false (Ask.ask a n p) = Ask.fix a false n := by
  simp [Ask.fix]

theorem Ask.fix_ne {a i : α} (b : Bool) (n p : Ask α) (h : i ≠ a) :
    Ask.fix a b (Ask.ask i n p) = Ask.ask i (Ask.fix a b n) (Ask.fix a b p) := by
  simp [Ask.fix, h]

theorem Ask.fix_run (a : α) (b : Bool) (x : Finset α) (h : a ∈ x ↔ b = true) :
    ∀ U : Ask α, (Ask.fix a b U).run x = U.run x := by
  intro U
  induction U with
  | done g => rfl
  | ask i n p ihn ihp =>
    by_cases hi : i = a
    · rw [hi]
      by_cases ha : a ∈ x
      · have hb : b = true := h.mp ha
        rw [hb] at ihp ⊢
        rw [Ask.fix_true, Ask.run_pos ha]
        exact ihp
      · have hb : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd (h.mpr rfl) ha
        rw [hb] at ihn ⊢
        rw [Ask.fix_false, Ask.run_neg ha]
        exact ihn
    · rw [Ask.fix_ne b n p hi]
      by_cases hx : i ∈ x
      · rw [Ask.run_pos hx, Ask.run_pos hx]; exact ihp
      · rw [Ask.run_neg hx, Ask.run_neg hx]; exact ihn

theorem Ask.fix_items (a : α) (b : Bool) (x : Finset α) (h : a ∈ x ↔ b = true) (j : α)
    (hj : j ≠ a) : ∀ U : Ask α, (j ∈ (Ask.fix a b U).items x ↔ j ∈ U.items x) := by
  intro U
  induction U with
  | done g => exact Iff.rfl
  | ask i n p ihn ihp =>
    by_cases hi : i = a
    · rw [hi]
      by_cases ha : a ∈ x
      · have hb : b = true := h.mp ha
        rw [hb] at ihp ⊢
        rw [Ask.fix_true, Ask.items_pos ha]
        exact ⟨fun q => Finset.mem_insert_of_mem (ihp.mp q),
          fun q => ihp.mpr ((Finset.mem_insert.mp q).resolve_left hj)⟩
      · have hb : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd (h.mpr rfl) ha
        rw [hb] at ihn ⊢
        rw [Ask.fix_false, Ask.items_neg ha]
        exact ⟨fun q => Finset.mem_insert_of_mem (ihn.mp q),
          fun q => ihn.mpr ((Finset.mem_insert.mp q).resolve_left hj)⟩
    · rw [Ask.fix_ne b n p hi]
      by_cases hx : i ∈ x
      · rw [Ask.items_pos hx, Ask.items_pos hx]
        constructor
        · intro q
          rcases Finset.mem_insert.mp q with e | q
          · rw [e]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (ihp.mp q)
        · intro q
          rcases Finset.mem_insert.mp q with e | q
          · rw [e]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (ihp.mpr q)
      · rw [Ask.items_neg hx, Ask.items_neg hx]
        constructor
        · intro q
          rcases Finset.mem_insert.mp q with e | q
          · rw [e]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (ihn.mp q)
        · intro q
          rcases Finset.mem_insert.mp q with e | q
          · rw [e]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (ihn.mpr q)

/-- Leaving out tests never costs more, and saves a test if `a` was tested. -/
theorem Ask.fix_cost (a : α) (b : Bool) (x : Finset α) (h : a ∈ x ↔ b = true) :
    ∀ U : Ask α, (Ask.fix a b U).cost x ≤ U.cost x ∧
      (a ∈ U.items x → (Ask.fix a b U).cost x + 1 ≤ U.cost x) := by
  intro U
  induction U with
  | done g => exact ⟨le_refl _, fun q => absurd q (Finset.notMem_empty_aux a)⟩
  | ask i n p ihn ihp =>
    by_cases hi : i = a
    · rw [hi]
      by_cases ha : a ∈ x
      · have hb : b = true := h.mp ha
        rw [hb] at ihp ⊢
        rw [Ask.fix_true, Ask.cost_pos ha]
        have h1 := ihp.1
        exact ⟨by omega, fun _ => by omega⟩
      · have hb : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd (h.mpr rfl) ha
        rw [hb] at ihn ⊢
        rw [Ask.fix_false, Ask.cost_neg ha]
        have h1 := ihn.1
        exact ⟨by omega, fun _ => by omega⟩
    · rw [Ask.fix_ne b n p hi]
      by_cases hx : i ∈ x
      · rw [Ask.cost_pos hx, Ask.cost_pos hx, Ask.items_pos hx]
        have h1 := ihp.1
        refine ⟨by omega, fun q => ?_⟩
        have h2 := ihp.2 ((Finset.mem_insert.mp q).resolve_left (fun e => hi e.symm))
        omega
      · rw [Ask.cost_neg hx, Ask.cost_neg hx, Ask.items_neg hx]
        have h1 := ihn.1
        refine ⟨by omega, fun q => ?_⟩
        have h2 := ihn.2 ((Finset.mem_insert.mp q).resolve_left (fun e => hi e.symm))
        omega

/-- Replace a pool, listed as `l`, by single tests that stop at the first positive person. -/
def build : List α → Ask α → Ask α → Ask α
  | [], U0, _ => U0
  | a :: l, U0, U1 => .ask a (build l U0 (Ask.fix a false U1)) (Ask.fix a true U1)

theorem build_cons (a : α) (l : List α) (U0 U1 : Ask α) :
    build (a :: l) U0 U1 = .ask a (build l U0 (Ask.fix a false U1)) (Ask.fix a true U1) := rfl

theorem build_neg (U0 : Ask α) (x : Finset α) : ∀ (l : List α) (U1 : Ask α),
    (∀ a, a ∈ l → a ∉ x) →
      (build l U0 U1).run x = U0.run x ∧ (build l U0 U1).cost x = l.length + U0.cost x := by
  intro l
  induction l with
  | nil =>
    intro U1 _
    refine ⟨rfl, ?_⟩
    show U0.cost x = 0 + U0.cost x
    omega
  | cons a l ih =>
    intro U1 h
    have ha : a ∉ x := h a (by simp)
    have h2 := ih (Ask.fix a false U1) (fun b hb => h b (by simp [hb]))
    rw [build_cons, Ask.run_neg ha, Ask.cost_neg ha, h2.1, h2.2]
    refine ⟨rfl, ?_⟩
    have hlen : (a :: l).length = l.length + 1 := List.length_cons
    omega

theorem build_pos_run (U0 : Ask α) (x : Finset α) : ∀ (l : List α) (U1 : Ask α),
    (∃ a, a ∈ l ∧ a ∈ x) → (build l U0 U1).run x = U1.run x := by
  intro l
  induction l with
  | nil =>
    intro U1 h
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | cons a l ih =>
    intro U1 h
    by_cases ha : a ∈ x
    · rw [build_cons, Ask.run_pos ha]
      exact Ask.fix_run a true x (by simp [ha]) U1
    · obtain ⟨b, hb, hbx⟩ := h
      have hbl : b ∈ l := by
        rcases List.mem_cons.mp hb with e | e
        · exfalso
          apply ha
          rw [← e]
          exact hbx
        · exact e
      rw [build_cons, Ask.run_neg ha, ih (Ask.fix a false U1) ⟨b, hbl, hbx⟩]
      exact Ask.fix_run a false x (by simp [ha]) U1

/-- The new tree costs at most one test more than `U1`, and no more than `U1` when every infected
person of the pool is tested in `U1`. -/
theorem build_pos_cost (U0 : Ask α) (x : Finset α) : ∀ (l : List α) (U1 : Ask α), l.Nodup →
    (∀ a, a ∈ l → a ∉ x → a ∈ U1.items x) → (∃ a, a ∈ l ∧ a ∈ x) →
      (build l U0 U1).cost x ≤ U1.cost x + 1 ∧
      ((∀ a, a ∈ l → a ∈ x → a ∈ U1.items x) → (build l U0 U1).cost x ≤ U1.cost x) := by
  intro l
  induction l with
  | nil =>
    intro U1 _ _ h
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | cons a l ih =>
    intro U1 hl hz h
    have hal : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    by_cases ha : a ∈ x
    · have hc := Ask.fix_cost a true x (by simp [ha]) U1
      rw [build_cons, Ask.cost_pos ha]
      have h1 := hc.1
      refine ⟨by omega, fun hg => ?_⟩
      have h2 := hc.2 (hg a (by simp) ha)
      omega
    · have hfa : a ∈ x ↔ false = true := by simp [ha]
      obtain ⟨b, hb, hbx⟩ := h
      have hbl : b ∈ l := by
        rcases List.mem_cons.mp hb with e | e
        · exfalso
          apply ha
          rw [← e]
          exact hbx
        · exact e
      have hneq : ∀ c, c ∈ l → c ≠ a := by
        intro c hc e
        apply hal
        rw [← e]
        exact hc
      have hc := Ask.fix_cost a false x hfa U1
      have h2 := hc.2 (hz a (by simp) ha)
      have h3 := ih (Ask.fix a false U1) hl'
        (fun c hc' hcx => (Ask.fix_items a false x hfa c (hneq c hc') U1).mpr
          (hz c (by simp [hc']) hcx)) ⟨b, hbl, hbx⟩
      rw [build_cons, Ask.cost_neg ha]
      have h4 := h3.1
      refine ⟨by omega, fun hg => ?_⟩
      have h5 := h3.2 (fun c hc' hcx => (Ask.fix_items a false x hfa c (hneq c hc') U1).mpr
          (hg c (by simp [hc']) hcx))
      omega

/-! ## 3. The counting step -/

theorem sum_two_le (μ : Finset α → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z P : Finset (Finset α))
    (A : Finset α → Finset α) (f g : Finset α → α → Finset α)
    (hf : ∀ z ∈ Z, ∀ i ∈ A z, f z i ∈ P) (hg : ∀ z ∈ Z, ∀ i ∈ A z, g z i ∈ P)
    (hff : ∀ z ∈ Z, ∀ i ∈ A z, ∀ z' ∈ Z, ∀ i' ∈ A z', f z i = f z' i' → z = z' ∧ i = i')
    (hgg : ∀ z ∈ Z, ∀ i ∈ A z, ∀ z' ∈ Z, ∀ i' ∈ A z', g z i = g z' i' → z = z' ∧ i = i')
    (hfg : ∀ z ∈ Z, ∀ i ∈ A z, ∀ z' ∈ Z, ∀ i' ∈ A z', f z i ≠ g z' i') :
    ∑ z ∈ Z, ∑ i ∈ A z, (μ (f z i) + μ (g z i)) ≤ ∑ x ∈ P, μ x := by
  have hF : Set.InjOn (fun p : (_ : Finset α) × α => f p.1 p.2)
      (↑(Z.sigma A) : Set ((_ : Finset α) × α)) := by
    rintro ⟨z, i⟩ hp ⟨z', i'⟩ hp' heq
    have h1 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
    have h2 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp')
    obtain ⟨e1, e2⟩ := hff z h1.1 i h1.2 z' h2.1 i' h2.2 heq
    subst e1
    subst e2
    rfl
  have hG : Set.InjOn (fun p : (_ : Finset α) × α => g p.1 p.2)
      (↑(Z.sigma A) : Set ((_ : Finset α) × α)) := by
    rintro ⟨z, i⟩ hp ⟨z', i'⟩ hp' heq
    have h1 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
    have h2 := Finset.mem_sigma.mp (Finset.mem_coe.mp hp')
    obtain ⟨e1, e2⟩ := hgg z h1.1 i h1.2 z' h2.1 i' h2.2 heq
    subst e1
    subst e2
    rfl
  have hdisj : Disjoint ((Z.sigma A).image (fun p : (_ : Finset α) × α => f p.1 p.2))
      ((Z.sigma A).image (fun p : (_ : Finset α) × α => g p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hx
    obtain ⟨p', hp', e'⟩ := Finset.mem_image.mp hx'
    have h1 := Finset.mem_sigma.mp hp
    have h2 := Finset.mem_sigma.mp hp'
    exact hfg p.1 h1.1 p.2 h1.2 p'.1 h2.1 p'.2 h2.2 (e.trans e'.symm)
  have hsub : (Z.sigma A).image (fun p : (_ : Finset α) × α => f p.1 p.2) ∪
      (Z.sigma A).image (fun p : (_ : Finset α) × α => g p.1 p.2) ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hx
      have h1 := Finset.mem_sigma.mp hp
      rw [← e]
      exact hf p.1 h1.1 p.2 h1.2
    · obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hx
      have h1 := Finset.mem_sigma.mp hp
      rw [← e]
      exact hg p.1 h1.1 p.2 h1.2
  have s1 : ∑ z ∈ Z, ∑ i ∈ A z, (μ (f z i) + μ (g z i)) =
      ∑ p ∈ Z.sigma A, (μ (f p.1 p.2) + μ (g p.1 p.2)) :=
    (Finset.sum_sigma Z A
      (fun p : (_ : Finset α) × α => μ (f p.1 p.2) + μ (g p.1 p.2))).symm
  have s2 : ∑ x ∈ (Z.sigma A).image (fun p : (_ : Finset α) × α => f p.1 p.2), μ x =
      ∑ p ∈ Z.sigma A, μ (f p.1 p.2) := Finset.sum_image hF
  have s3 : ∑ x ∈ (Z.sigma A).image (fun p : (_ : Finset α) × α => g p.1 p.2), μ x =
      ∑ p ∈ Z.sigma A, μ (g p.1 p.2) := Finset.sum_image hG
  have s4 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := μ) (fun x _ _ => hμ x)
  rw [Finset.sum_union hdisj, s2, s3] at s4
  rw [s1, Finset.sum_add_distrib]
  exact s4

/-- Pay for the tests lost at states where the pool `S` is healthy with the tests gained at states
where one or two people of `S` are infected. -/
theorem charge (μ : Finset α → ℝ) (d : α → Finset α → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hd : ∀ i x, 0 ≤ d i x)
    (hrule : ∀ i j x, i ≠ j → i ∉ x → j ∉ x →
      μ x ≤ μ (insert i x) + μ (insert j (insert i x)) + d i x)
    (S : Finset α) (Z P : Finset (Finset α)) (e : Finset α → α)
    (hZ : ∀ z ∈ Z, Disjoint S z) (he : ∀ z ∈ Z, e z ∈ S)
    (h1 : ∀ z ∈ Z, ∀ i ∈ S, i ≠ e z → insert i z ∈ P)
    (h2 : ∀ z ∈ Z, ∀ i ∈ S, i ≠ e z → insert (e z) (insert i z) ∈ P) :
    (S.card : ℝ) * ∑ z ∈ Z, μ z - ∑ z ∈ Z, μ z ≤
      ∑ x ∈ P, μ x + ∑ z ∈ Z, ∑ i ∈ S, d i z := by
  have hnot : ∀ z ∈ Z, ∀ i ∈ S, i ∉ z := fun z hz i hi => Finset.disjoint_left.mp (hZ z hz) hi
  have hb1 : ∀ z ∈ Z, ∀ i ∈ S, (insert i z) \ S = z := by
    intro z hz i hi
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (by rw [h]; exact hi) h'
      · exact h
    · intro h
      exact ⟨Or.inr h, fun h' => hnot z hz a h' h⟩
  have hb2 : ∀ z ∈ Z, ∀ i ∈ S, (insert (e z) (insert i z)) \ S = z := by
    intro z hz i hi
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h | h | h, h'⟩
      · exact absurd (by rw [h]; exact he z hz) h'
      · exact absurd (by rw [h]; exact hi) h'
      · exact h
    · intro h
      exact ⟨Or.inr (Or.inr h), fun h' => hnot z hz a h' h⟩
  have key : ∀ z ∈ Z, (S.card : ℝ) * μ z - μ z ≤
      ∑ i ∈ S.erase (e z), (μ (insert i z) + μ (insert (e z) (insert i z))) +
        ∑ i ∈ S, d i z := by
    intro z hz
    have hcard : (((S.erase (e z)).card : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      have h := Finset.card_erase_add_one (he z hz)
      have h' : (((S.erase (e z)).card + 1 : ℕ) : ℝ) = (S.card : ℝ) := by rw [h]
      push_cast at h'
      linarith
    have ha : ∑ _i ∈ S.erase (e z), μ z = (S.card : ℝ) * μ z - μ z := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    have hb : ∑ i ∈ S.erase (e z), d i z ≤ ∑ i ∈ S, d i z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hd i z
    have hc : ∑ _i ∈ S.erase (e z), μ z ≤
        ∑ i ∈ S.erase (e z), ((μ (insert i z) + μ (insert (e z) (insert i z))) + d i z) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_erase.mp hi
      exact hrule i (e z) z hi'.1 (hnot z hz i hi'.2) (hnot z hz _ (he z hz))
    have hs : ∑ i ∈ S.erase (e z), ((μ (insert i z) + μ (insert (e z) (insert i z))) + d i z) =
        ∑ i ∈ S.erase (e z), (μ (insert i z) + μ (insert (e z) (insert i z))) +
          ∑ i ∈ S.erase (e z), d i z := Finset.sum_add_distrib
    linarith
  have step1 := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at step1
  have step2 : ∑ z ∈ Z, ∑ i ∈ S.erase (e z), (μ (insert i z) + μ (insert (e z) (insert i z)))
      ≤ ∑ x ∈ P, μ x := by
    refine sum_two_le μ hμ Z P (fun z => S.erase (e z)) (fun z i => insert i z)
      (fun z i => insert (e z) (insert i z)) ?_ ?_ ?_ ?_ ?_
    · intro z hz i hi
      have hi' := Finset.mem_erase.mp hi
      exact h1 z hz i hi'.2 hi'.1
    · intro z hz i hi
      have hi' := Finset.mem_erase.mp hi
      exact h2 z hz i hi'.2 hi'.1
    · intro z hz i hi z' hz' i' hi' heq
      have hi1 := (Finset.mem_erase.mp hi).2
      have hi2 := (Finset.mem_erase.mp hi').2
      have heq' : insert i z = insert i' z' := heq
      have hzz : z = z' := by rw [← hb1 z hz i hi1, heq', hb1 z' hz' i' hi2]
      refine ⟨hzz, ?_⟩
      have hm : i ∈ insert i' z' := by rw [← heq']; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact absurd h (hnot z' hz' i hi1)
    · intro z hz i hi z' hz' i' hi' heq
      have hne := (Finset.mem_erase.mp hi).1
      have hi1 := (Finset.mem_erase.mp hi).2
      have hi2 := (Finset.mem_erase.mp hi').2
      have heq' : insert (e z) (insert i z) = insert (e z') (insert i' z') := heq
      have hzz : z = z' := by rw [← hb2 z hz i hi1, heq', hb2 z' hz' i' hi2]
      refine ⟨hzz, ?_⟩
      have hm : i ∈ insert (e z') (insert i' z') := by
        rw [← heq']
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd (by rw [hzz]; exact h) hne
      · rcases Finset.mem_insert.mp h with h | h
        · exact h
        · exact absurd h (hnot z' hz' i hi1)
    · intro z hz i hi z' hz' i' hi' heq
      have hne := (Finset.mem_erase.mp hi).1
      have hi1 := (Finset.mem_erase.mp hi).2
      have hi2 := (Finset.mem_erase.mp hi').2
      have heq' : insert i z = insert (e z') (insert i' z') := heq
      have hzz : z = z' := by rw [← hb1 z hz i hi1, heq', hb2 z' hz' i' hi2]
      have hm : e z' ∈ insert i z := by rw [heq']; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact hne (by rw [hzz]; exact h.symm)
      · exact hnot z hz _ (he z' hz') h
  linarith

end Basic

/-! ## 4. Every pooled strategy can be replaced by single tests -/

section Main

variable {α : Type} [Fintype α] [DecidableEq α]

theorem exists_ask (μ : Finset α → ℝ) (d : α → Finset α → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hd : ∀ i x, 0 ≤ d i x)
    (hrule : ∀ i j x, i ≠ j → i ∉ x → j ∉ x →
      μ x ≤ μ (insert i x) + μ (insert j (insert i x)) + d i x) :
    ∀ (T : Strategy α) (F : Finset (Finset α)) (N : Finset α),
      (∀ x ∈ F, Disjoint N x) → (∀ x ∈ F, ∀ i, i ∉ N → insert i x ∈ F) →
      (∀ x ∈ F, T.run x = x) →
      ∃ U : Ask α, (∀ x ∈ F, U.run x = x) ∧
        ∑ x ∈ F, μ x * (U.cost x : ℝ) ≤
          ∑ x ∈ F, μ x * (T.cost x : ℝ) + ∑ x ∈ F, ∑ i ∈ (N ∪ x)ᶜ, d i x := by
  classical
  intro T
  induction T with
  | stop g =>
    intro F N _ _ hT
    refine ⟨.done g, fun x hx => hT x hx, ?_⟩
    have h0 : ∑ x ∈ F, μ x * (((Ask.done g).cost x : ℕ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have : (Ask.done g).cost x = 0 := rfl
      rw [this, Nat.cast_zero, mul_zero]
    have h1 : 0 ≤ ∑ x ∈ F, μ x * (((Strategy.stop g).cost x : ℕ) : ℝ) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (Nat.cast_nonneg _)
    have h2 : 0 ≤ ∑ x ∈ F, ∑ i ∈ (N ∪ x)ᶜ, d i x :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => hd i x
    linarith
  | test S n p ihn ihp =>
    intro F N hN hup hT
    obtain ⟨F0, hF0⟩ : ∃ F0, F0 = F.filter (fun x => Disjoint S x) := ⟨_, rfl⟩
    obtain ⟨F1, hF1⟩ : ∃ F1, F1 = F.filter (fun x => ¬ Disjoint S x) := ⟨_, rfl⟩
    have m0 : ∀ x, x ∈ F0 ↔ x ∈ F ∧ Disjoint S x := by
      intro x; rw [hF0, Finset.mem_filter]
    have m1 : ∀ x, x ∈ F1 ↔ x ∈ F ∧ ¬ Disjoint S x := by
      intro x; rw [hF1, Finset.mem_filter]
    have sumF : ∀ f : Finset α → ℝ, ∑ x ∈ F, f x = ∑ x ∈ F0, f x + ∑ x ∈ F1, f x := by
      intro f
      rw [hF0, hF1]
      exact (Finset.sum_filter_add_sum_filter_not F (fun x => Disjoint S x) f).symm
    have up1 : ∀ x ∈ F1, ∀ i, i ∉ N → insert i x ∈ F1 := by
      intro x hx i hi
      have hx' := (m1 x).mp hx
      exact (m1 _).mpr ⟨hup x hx'.1 i hi,
        fun h => hx'.2 (Finset.disjoint_insert_right.mp h).2⟩
    -- induction hypotheses for the two outcomes
    obtain ⟨U0, hU0, c0⟩ := ihn F0 (N ∪ S)
      (fun x hx => Finset.disjoint_union_left.mpr ⟨hN x ((m0 x).mp hx).1, ((m0 x).mp hx).2⟩)
      (fun x hx i hi => (m0 _).mpr
        ⟨hup x ((m0 x).mp hx).1 i (fun h => hi (Finset.mem_union_left _ h)),
          Finset.disjoint_insert_right.mpr
            ⟨fun h => hi (Finset.mem_union_right _ h), ((m0 x).mp hx).2⟩⟩)
      (fun x hx => by
        have h := hT x ((m0 x).mp hx).1
        rw [Strategy.run_neg ((m0 x).mp hx).2] at h
        exact h)
    obtain ⟨U1, hU1, c1⟩ := ihp F1 N
      (fun x hx => hN x ((m1 x).mp hx).1) up1
      (fun x hx => by
        have h := hT x ((m1 x).mp hx).1
        rw [Strategy.run_pos ((m1 x).mp hx).2] at h
        exact h)
    -- people of the pool who are not yet known to be healthy
    have hS0 : ∀ x ∈ F0, ∀ a, a ∈ S \ N → a ∉ x := by
      intro x hx a ha
      exact Finset.disjoint_left.mp ((m0 x).mp hx).2 (Finset.mem_sdiff.mp ha).1
    have hS1 : ∀ x ∈ F1, ∃ a, a ∈ (S \ N).toList ∧ a ∈ x := by
      intro x hx
      obtain ⟨a, haS, hax⟩ := Finset.not_disjoint_iff.mp ((m1 x).mp hx).2
      refine ⟨a, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨haS, fun haN => ?_⟩), hax⟩
      exact Finset.disjoint_left.mp (hN x ((m1 x).mp hx).1) haN hax
    -- healthy people outside `N` are always tested in `U1`
    have z1 : ∀ x ∈ F1, ∀ a, a ∈ S \ N → a ∉ x → a ∈ U1.items x := by
      intro x hx a ha hax
      have hxa := up1 x hx a (Finset.mem_sdiff.mp ha).2
      refine Ask.mem_items_of_flip U1 x (insert a x) a (hU1 x hx) (hU1 _ hxa) ?_ ?_
      · intro q
        apply hax
        rw [q]
        exact Finset.mem_insert_self _ _
      · intro j hj
        simp [hj]
    have k0 : ∀ x ∈ F0, (build (S \ N).toList U0 U1).run x = U0.run x ∧
        (build (S \ N).toList U0 U1).cost x = (S \ N).card + U0.cost x := by
      intro x hx
      have h := build_neg U0 x (S \ N).toList U1
        (fun a ha => hS0 x hx a (Finset.mem_toList.mp ha))
      rw [Finset.length_toList] at h
      exact h
    have k1 := fun x (hx : x ∈ F1) => build_pos_cost U0 x (S \ N).toList U1
      (Finset.nodup_toList _) (fun a ha hax => z1 x hx a (Finset.mem_toList.mp ha) hax)
      (hS1 x hx)
    refine ⟨build (S \ N).toList U0 U1, ?_, ?_⟩
    · intro x hx
      by_cases hSx : Disjoint S x
      · have hx0 := (m0 x).mpr ⟨hx, hSx⟩
        rw [(k0 x hx0).1]
        exact hU0 x hx0
      · have hx1 := (m1 x).mpr ⟨hx, hSx⟩
        rw [build_pos_run U0 x (S \ N).toList U1 (hS1 x hx1)]
        exact hU1 x hx1
    -- the states that gain a test
    obtain ⟨P, hP⟩ : ∃ P, P = F1.filter
        (fun x => ∀ a, a ∈ S \ N → a ∈ x → a ∈ U1.items x) := ⟨_, rfl⟩
    have mP : ∀ x, x ∈ P ↔ x ∈ F1 ∧ ∀ a, a ∈ S \ N → a ∈ x → a ∈ U1.items x := by
      intro x; rw [hP, Finset.mem_filter]
    have hch : ((S \ N).card : ℝ) * ∑ z ∈ F0, μ z - ∑ z ∈ F0, μ z ≤
        ∑ x ∈ P, μ x + ∑ z ∈ F0, ∑ i ∈ S \ N, d i z := by
      rcases (S \ N).eq_empty_or_nonempty with hS | ⟨s0, hs0⟩
      · have a1 : 0 ≤ ∑ z ∈ F0, μ z := Finset.sum_nonneg fun z _ => hμ z
        have a2 : 0 ≤ ∑ x ∈ P, μ x := Finset.sum_nonneg fun z _ => hμ z
        have a3 : 0 ≤ ∑ z ∈ F0, ∑ i ∈ S \ N, d i z :=
          Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ => hd i z
        have a4 : ((S \ N).card : ℝ) = 0 := by rw [hS, Finset.card_empty, Nat.cast_zero]
        rw [a4, zero_mul]
        linarith
      · haveI : Nonempty α := ⟨s0⟩
        have hex : ∀ z ∈ F0, ∃ e, e ∈ S \ N ∧ ∀ i, i ∈ S \ N → i ≠ e →
            insert i z ∈ P ∧ insert e (insert i z) ∈ P := by
          intro z hz
          have hz' := (m0 z).mp hz
          have nz : ∀ i, i ∈ S \ N → i ∉ z := hS0 z hz
          have in1 : ∀ i, i ∈ S \ N → insert i z ∈ F1 := by
            intro i hi
            refine (m1 _).mpr ⟨hup z hz'.1 i (Finset.mem_sdiff.mp hi).2, fun h => ?_⟩
            exact Finset.disjoint_left.mp h (Finset.mem_sdiff.mp hi).1
              (Finset.mem_insert_self i z)
          have in2 : ∀ i, i ∈ S \ N → ∀ j, j ∈ S \ N → insert j (insert i z) ∈ F1 :=
            fun i hi j hj => up1 _ (in1 i hi) j (Finset.mem_sdiff.mp hj).2
          obtain ⟨e, he, hgood⟩ : ∃ e, e ∈ S \ N ∧ ∀ i, i ∈ S \ N → i ≠ e →
              i ∈ U1.items (insert i z) := by
            by_cases h : ∃ i0, i0 ∈ S \ N ∧ i0 ∉ U1.items (insert i0 z)
            · obtain ⟨i0, hi0, hn⟩ := h
              refine ⟨i0, hi0, fun i hi hne => ?_⟩
              by_contra hni
              have hx1 : i0 ∉ U1.items (insert i z) :=
                Ask.exchange (insert i z) (insert i0 z) i i0
                  (fun j hj hj' => by simp [hj, hj']) U1 hni hn
              refine hx1 (z1 (insert i z) (in1 i hi) i0 hi0 fun q => ?_)
              rcases Finset.mem_insert.mp q with q | q
              · exact hne q.symm
              · exact nz i0 hi0 q
            · refine ⟨s0, hs0, fun i hi _ => ?_⟩
              by_contra hc
              exact h ⟨i, hi, hc⟩
          refine ⟨e, he, fun i hi hne => ⟨(mP _).mpr ⟨in1 i hi, ?_⟩,
            (mP _).mpr ⟨in2 i hi e he, ?_⟩⟩⟩
          · intro a ha hax
            rcases Finset.mem_insert.mp hax with h | h
            · rw [h]
              exact hgood i hi hne
            · exact absurd h (nz a ha)
          · intro a ha hax
            rcases Finset.mem_insert.mp hax with h | h
            · rw [h]
              refine Ask.mem_items_of_flip U1 _ (insert i z) e (hU1 _ (in2 i hi e he))
                (hU1 _ (in1 i hi)) ?_ ?_
              · intro q
                have hm : e ∈ insert i z := by
                  rw [← q]
                  exact Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp hm with r | r
                · exact hne r.symm
                · exact nz e he r
              · intro j hj
                simp [hj]
            · rcases Finset.mem_insert.mp h with h | h
              · rw [h]
                refine Ask.mem_items_of_flip U1 _ (insert e z) i (hU1 _ (in2 i hi e he))
                  (hU1 _ (in1 e he)) ?_ ?_
                · intro q
                  have hm : i ∈ insert e z := by
                    rw [← q]
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  rcases Finset.mem_insert.mp hm with r | r
                  · exact hne r
                  · exact nz i hi r
                · intro j hj
                  simp [hj]
              · exact absurd h (nz a ha)
        choose! e he using hex
        exact charge μ d hμ hd hrule (S \ N) F0 P e
          (fun z hz => Finset.disjoint_left.mpr fun a ha => hS0 z hz a ha)
          (fun z hz => (he z hz).1)
          (fun z hz i hi hne => ((he z hz).2 i hi hne).1)
          (fun z hz i hi hne => ((he z hz).2 i hi hne).2)
    -- bookkeeping
    have A0 : ∑ x ∈ F0, μ x * ((build (S \ N).toList U0 U1).cost x : ℝ) =
        ((S \ N).card : ℝ) * ∑ x ∈ F0, μ x + ∑ x ∈ F0, μ x * (U0.cost x : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(k0 x hx).2]
      push_cast
      ring
    have A1 : ∑ x ∈ F1, μ x * ((build (S \ N).toList U0 U1).cost x : ℝ) + ∑ x ∈ P, μ x ≤
        ∑ x ∈ F1, μ x * (U1.cost x : ℝ) + ∑ x ∈ F1, μ x := by
      rw [hP, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx => ?_
      split_ifs with hg
      · have hn := (k1 x hx).2 (fun a ha hax => hg a (Finset.mem_toList.mp ha) hax)
        have hr : ((build (S \ N).toList U0 U1).cost x : ℝ) ≤ (U1.cost x : ℝ) := by
          exact_mod_cast hn
        have := mul_le_mul_of_nonneg_left hr (hμ x)
        linarith
      · have hn := (k1 x hx).1
        have hr : ((build (S \ N).toList U0 U1).cost x : ℝ) ≤ (U1.cost x : ℝ) + 1 := by
          exact_mod_cast hn
        have h := mul_le_mul_of_nonneg_left hr (hμ x)
        rw [mul_add, mul_one] at h
        linarith
    have B0 : ∑ x ∈ F0, μ x * ((Strategy.test S n p).cost x : ℝ) =
        ∑ x ∈ F0, μ x + ∑ x ∈ F0, μ x * (n.cost x : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Strategy.cost_neg ((m0 x).mp hx).2]
      push_cast
      ring
    have B1 : ∑ x ∈ F1, μ x * ((Strategy.test S n p).cost x : ℝ) =
        ∑ x ∈ F1, μ x + ∑ x ∈ F1, μ x * (p.cost x : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Strategy.cost_pos ((m1 x).mp hx).2]
      push_cast
      ring
    have D0 : ∑ x ∈ F0, ∑ i ∈ (N ∪ x)ᶜ, d i x =
        ∑ x ∈ F0, ∑ i ∈ (N ∪ S ∪ x)ᶜ, d i x + ∑ x ∈ F0, ∑ i ∈ S \ N, d i x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hset : (N ∪ x)ᶜ = (N ∪ S ∪ x)ᶜ ∪ (S \ N) := by
        ext a
        have hax : a ∈ S → a ∉ x := fun h => Finset.disjoint_left.mp ((m0 x).mp hx).2 h
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hdis : Disjoint (N ∪ S ∪ x)ᶜ (S \ N) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff] at ha hb
        tauto
      rw [hset, Finset.sum_union hdis]
    have s1 := sumF (fun x => μ x * ((build (S \ N).toList U0 U1).cost x : ℝ))
    have s2 := sumF (fun x => μ x * ((Strategy.test S n p).cost x : ℝ))
    have s3 := sumF (fun x => ∑ i ∈ (N ∪ x)ᶜ, d i x)
    simp only at s1 s2 s3
    linarith

/-- The expected number of tests. -/
noncomputable def expected (μ : Finset α → ℝ) (T : Strategy α) : ℝ := ∑ x, μ x * (T.cost x : ℝ)

/-- General lower bound: `d` measures how badly the pair rule may fail. -/
theorem lower_bound (μ : Finset α → ℝ) (d : α → Finset α → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) (hd : ∀ i x, 0 ≤ d i x)
    (hrule : ∀ i j x, i ≠ j → i ∉ x → j ∉ x →
      μ x ≤ μ (insert i x) + μ (insert j (insert i x)) + d i x)
    (T : Strategy α) (hT : T.Correct) :
    (Fintype.card α : ℝ) ≤ expected μ T + ∑ x, ∑ i ∈ xᶜ, d i x := by
  obtain ⟨U, hU, hc⟩ := exists_ask μ d hμ hd hrule T Finset.univ ∅
    (fun x _ => Finset.disjoint_empty_left x) (fun x _ i _ => Finset.mem_univ _)
    (fun x _ => hT x)
  simp only [Finset.empty_union] at hc
  have hall : ∀ x, Fintype.card α ≤ U.cost x := by
    intro x
    have hitems : U.items x = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun i => ?_
      by_cases hi : i ∈ x
      · refine Ask.mem_items_of_flip U x (x.erase i) i (hU x (Finset.mem_univ _))
          (hU _ (Finset.mem_univ _)) ?_ ?_
        · intro q
          have h1 : i ∈ x.erase i := by
            rw [← q]
            exact hi
          exact (Finset.mem_erase.mp h1).1 rfl
        · intro j hj
          simp [hj]
      · refine Ask.mem_items_of_flip U x (insert i x) i (hU x (Finset.mem_univ _))
          (hU _ (Finset.mem_univ _)) ?_ ?_
        · intro q
          apply hi
          rw [q]
          exact Finset.mem_insert_self _ _
        · intro j hj
          simp [hj]
    have h := Ask.card_items_le x U
    rw [hitems, Finset.card_univ] at h
    exact h
  have h1 : (Fintype.card α : ℝ) = ∑ x : Finset α, μ x * (Fintype.card α : ℝ) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have h2 : ∑ x : Finset α, μ x * (Fintype.card α : ℝ) ≤ ∑ x, μ x * (U.cost x : ℝ) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
    exact_mod_cast hall x
  unfold expected
  linarith

/-! ## 5. The bound on the saving, for every law -/

/-- The largest failure of the pair rule at person `i` and state `x`. -/
noncomputable def loss (μ : Finset α → ℝ) (i : α) (x : Finset α) : ℝ :=
  if h : (Finset.univ.filter fun j => j ≠ i ∧ j ∉ x).Nonempty then
    max 0 ((Finset.univ.filter fun j => j ≠ i ∧ j ∉ x).sup' h
      fun j => μ x - μ (insert i x) - μ (insert j (insert i x)))
  else 0

theorem loss_nonneg (μ : Finset α → ℝ) (i : α) (x : Finset α) : 0 ≤ loss μ i x := by
  unfold loss
  split_ifs
  · exact le_max_left _ _
  · exact le_refl _

theorem le_loss (μ : Finset α → ℝ) (i j : α) (x : Finset α) (hij : i ≠ j) (hj : j ∉ x) :
    μ x ≤ μ (insert i x) + μ (insert j (insert i x)) + loss μ i x := by
  have hm : j ∈ Finset.univ.filter fun j => j ≠ i ∧ j ∉ x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, hj⟩
  have hne : (Finset.univ.filter fun j => j ≠ i ∧ j ∉ x).Nonempty := ⟨j, hm⟩
  have h1 : μ x - μ (insert i x) - μ (insert j (insert i x)) ≤
      (Finset.univ.filter fun j => j ≠ i ∧ j ∉ x).sup' hne
        (fun j => μ x - μ (insert i x) - μ (insert j (insert i x))) :=
    Finset.le_sup' (fun j => μ x - μ (insert i x) - μ (insert j (insert i x))) hm
  have h2 : loss μ i x = max 0 ((Finset.univ.filter fun j => j ≠ i ∧ j ∉ x).sup' hne
        (fun j => μ x - μ (insert i x) - μ (insert j (insert i x)))) := by
    unfold loss
    exact dif_pos hne
  have h3 := le_max_right (0 : ℝ) ((Finset.univ.filter fun j => j ≠ i ∧ j ∉ x).sup' hne
        (fun j => μ x - μ (insert i x) - μ (insert j (insert i x))))
  rw [← h2] at h3
  linarith

/-- **Theorem 1.** No correct strategy saves more than the total pair loss. -/
theorem saving_bound (μ : Finset α → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    (T : Strategy α) (hT : T.Correct) :
    (Fintype.card α : ℝ) ≤ expected μ T + ∑ x, ∑ i ∈ xᶜ, loss μ i x :=
  lower_bound μ (loss μ) hμ hsum (loss_nonneg μ)
    (fun i j x hij _ hj => le_loss μ i j x hij hj) T hT

/-! ## 6. When the rule fails, pooling one pair wins -/

/-- Test the people in `l` one by one, then continue with `k` applied to those found infected. -/
def askAll : List α → (Finset α → Strategy α) → Finset α → Strategy α
  | [], k, acc => k acc
  | a :: l, k, acc => .test {a} (askAll l k acc) (askAll l k (insert a acc))

theorem askAll_spec (k : Finset α → Strategy α) (x : Finset α) :
    ∀ (l : List α) (acc : Finset α),
      (askAll l k acc).run x = (k (acc ∪ l.toFinset.filter (fun b => b ∈ x))).run x ∧
      (askAll l k acc).cost x =
        l.length + (k (acc ∪ l.toFinset.filter (fun b => b ∈ x))).cost x := by
  intro l
  induction l with
  | nil => intro acc; simp [askAll]
  | cons a l ih =>
    intro acc
    have hlen : (a :: l).length = l.length + 1 := List.length_cons
    have hdef : askAll (a :: l) k acc =
        .test {a} (askAll l k acc) (askAll l k (insert a acc)) := rfl
    by_cases ha : a ∈ x
    · have hd : ¬ Disjoint ({a} : Finset α) x := fun q =>
        Finset.disjoint_singleton_left.mp q ha
      have hs : acc ∪ (a :: l).toFinset.filter (fun b => b ∈ x) =
          insert a acc ∪ l.toFinset.filter (fun b => b ∈ x) := by
        ext b
        by_cases hb : b = a
        · simp [hb, ha]
        · simp [hb]
      have h := ih (insert a acc)
      rw [hs, hdef, Strategy.run_pos hd, Strategy.cost_pos hd, h.1, h.2]
      exact ⟨rfl, by omega⟩
    · have hd : Disjoint ({a} : Finset α) x := Finset.disjoint_singleton_left.mpr ha
      have hs : acc ∪ (a :: l).toFinset.filter (fun b => b ∈ x) =
          acc ∪ l.toFinset.filter (fun b => b ∈ x) := by
        ext b
        by_cases hb : b = a
        · simp [hb, ha]
        · simp [hb]
      have h := ih acc
      rw [hs, hdef, Strategy.run_neg hd, Strategy.cost_neg hd, h.1, h.2]
      exact ⟨rfl, by omega⟩

/-- Testing everybody one by one. -/
noncomputable def oneByOne (α : Type) [Fintype α] [DecidableEq α] : Strategy α :=
  askAll (Finset.univ : Finset α).toList (fun g => .stop g) ∅

theorem oneByOne_correct : (oneByOne α).Correct := by
  intro x
  have h := (askAll_spec (fun g => Strategy.stop g) x (Finset.univ : Finset α).toList ∅).1
  unfold oneByOne
  rw [h, Strategy.run_stop, Finset.toList_toFinset]
  ext b
  simp

theorem oneByOne_cost (x : Finset α) : (oneByOne α).cost x = Fintype.card α := by
  have h := (askAll_spec (fun g => Strategy.stop g) x (Finset.univ : Finset α).toList ∅).2
  unfold oneByOne
  rw [h, Strategy.cost_stop, Finset.length_toList, Finset.card_univ, Nat.add_zero]

/-- The last two people: pool them exactly when everybody else looks like `x0`. -/
def lastTwo (i j : α) (x0 z : Finset α) : Strategy α :=
  if z = x0 then
    .test {i, j} (.stop z) (.test {i} (.stop (insert j z))
      (.test {j} (.stop (insert i z)) (.stop (insert j (insert i z)))))
  else
    .test {i} (.test {j} (.stop z) (.stop (insert j z)))
      (.test {j} (.stop (insert i z)) (.stop (insert j (insert i z))))

theorem lastTwo_spec {i j : α} (x0 : Finset α) (hi0 : i ∉ x0) (hj0 : j ∉ x0) (hij : i ≠ j)
    (y : Finset α) :
    (lastTwo i j x0 (y \ {i, j})).run y = y ∧
    (lastTwo i j x0 (y \ {i, j})).cost y + (if y = x0 then 1 else 0) =
      2 + (if y = insert i x0 then 1 else 0) +
        (if y = insert j (insert i x0) then 1 else 0) := by
  have d1p : i ∈ y → ¬ Disjoint ({i} : Finset α) y := fun h q =>
    Finset.disjoint_singleton_left.mp q h
  have d1n : i ∉ y → Disjoint ({i} : Finset α) y := fun h =>
    Finset.disjoint_singleton_left.mpr h
  have d2p : j ∈ y → ¬ Disjoint ({j} : Finset α) y := fun h q =>
    Finset.disjoint_singleton_left.mp q h
  have d2n : j ∉ y → Disjoint ({j} : Finset α) y := fun h =>
    Finset.disjoint_singleton_left.mpr h
  have d3n : i ∉ y → j ∉ y → Disjoint ({i, j} : Finset α) y := fun h1 h2 =>
    Finset.disjoint_insert_left.mpr ⟨h1, d2n h2⟩
  have d3p : i ∈ y → ¬ Disjoint ({i, j} : Finset α) y := fun h q =>
    (Finset.disjoint_insert_left.mp q).1 h
  have d3p' : j ∈ y → ¬ Disjoint ({i, j} : Finset α) y := fun h q =>
    d2p h (Finset.disjoint_insert_left.mp q).2
  have r11 : i ∈ y → j ∈ y → insert j (insert i (y \ {i, j})) = y := by
    intro hi hj
    ext b
    by_cases h1 : b = i
    · simp [h1, hi]
    · by_cases h2 : b = j
      · simp [h2, hj]
      · simp [h1, h2]
  have r10 : i ∈ y → j ∉ y → insert i (y \ {i, j}) = y := by
    intro hi hj
    ext b
    by_cases h1 : b = i
    · simp [h1, hi]
    · by_cases h2 : b = j
      · simp [h2, hj, hij.symm]
      · simp [h1, h2]
  have r01 : i ∉ y → j ∈ y → insert j (y \ {i, j}) = y := by
    intro hi hj
    ext b
    by_cases h1 : b = i
    · simp [h1, hi, hij]
    · by_cases h2 : b = j
      · simp [h2, hj]
      · simp [h1, h2]
  have r00 : i ∉ y → j ∉ y → y \ {i, j} = y := by
    intro hi hj
    ext b
    by_cases h1 : b = i
    · simp [h1, hi]
    · by_cases h2 : b = j
      · simp [h2, hj]
      · simp [h1, h2]
  have t0 : x0 \ {i, j} = x0 := by
    ext b
    by_cases h1 : b = i
    · simp [h1, hi0]
    · by_cases h2 : b = j
      · simp [h2, hj0]
      · simp [h1, h2]
  have t1 : (insert i x0) \ {i, j} = x0 := by
    ext b
    by_cases h1 : b = i
    · simp [h1, hi0]
    · by_cases h2 : b = j
      · simp [h2, hj0]
      · simp [h1, h2]
  have t2 : (insert j (insert i x0)) \ {i, j} = x0 := by
    ext b
    by_cases h1 : b = i
    · simp [h1, hi0]
    · by_cases h2 : b = j
      · simp [h2, hj0]
      · simp [h1, h2]
  by_cases hz : y \ {i, j} = x0
  · have L : lastTwo i j x0 (y \ {i, j}) =
        .test {i, j} (.stop (y \ {i, j})) (.test {i} (.stop (insert j (y \ {i, j})))
          (.test {j} (.stop (insert i (y \ {i, j})))
            (.stop (insert j (insert i (y \ {i, j})))))) := by
      unfold lastTwo
      exact if_pos hz
    by_cases hi : i ∈ y
    · have e1 : (if y = x0 then 1 else 0) = 0 := if_neg fun q => hi0 (by rw [← q]; exact hi)
      by_cases hj : j ∈ y
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + (1 + 0)) := by
          rw [L, Strategy.cost_pos (d3p hi), Strategy.cost_pos (d1p hi),
            Strategy.cost_pos (d2p hj), Strategy.cost_stop]
        have e2 : (if y = insert i x0 then 1 else 0) = 0 := if_neg fun q => by
          have hm : j ∈ insert i x0 := by rw [← q]; exact hj
          rcases Finset.mem_insert.mp hm with r | r
          · exact hij r.symm
          · exact hj0 r
        have e3 : (if y = insert j (insert i x0) then 1 else 0) = 1 :=
          if_pos (by rw [← hz]; exact (r11 hi hj).symm)
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_pos (d3p hi), Strategy.run_pos (d1p hi),
          Strategy.run_pos (d2p hj), Strategy.run_stop]
        exact r11 hi hj
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + (1 + 0)) := by
          rw [L, Strategy.cost_pos (d3p hi), Strategy.cost_pos (d1p hi),
            Strategy.cost_neg (d2n hj), Strategy.cost_stop]
        have e2 : (if y = insert i x0 then 1 else 0) = 1 :=
          if_pos (by rw [← hz]; exact (r10 hi hj).symm)
        have e3 : (if y = insert j (insert i x0) then 1 else 0) = 0 := if_neg fun q =>
          hj (by rw [q]; exact Finset.mem_insert_self _ _)
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_pos (d3p hi), Strategy.run_pos (d1p hi),
          Strategy.run_neg (d2n hj), Strategy.run_stop]
        exact r10 hi hj
    · have e2 : (if y = insert i x0 then 1 else 0) = 0 := if_neg fun q =>
        hi (by rw [q]; exact Finset.mem_insert_self _ _)
      have e3 : (if y = insert j (insert i x0) then 1 else 0) = 0 := if_neg fun q =>
        hi (by rw [q]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      by_cases hj : j ∈ y
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + 0) := by
          rw [L, Strategy.cost_pos (d3p' hj), Strategy.cost_neg (d1n hi), Strategy.cost_stop]
        have e1 : (if y = x0 then 1 else 0) = 0 := if_neg fun q => hj0 (by rw [← q]; exact hj)
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_pos (d3p' hj), Strategy.run_neg (d1n hi), Strategy.run_stop]
        exact r01 hi hj
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + 0 := by
          rw [L, Strategy.cost_neg (d3n hi hj), Strategy.cost_stop]
        have e1 : (if y = x0 then 1 else 0) = 1 := if_pos ((r00 hi hj).symm.trans hz)
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_neg (d3n hi hj), Strategy.run_stop]
        exact r00 hi hj
  · have L : lastTwo i j x0 (y \ {i, j}) =
        .test {i} (.test {j} (.stop (y \ {i, j})) (.stop (insert j (y \ {i, j}))))
          (.test {j} (.stop (insert i (y \ {i, j})))
            (.stop (insert j (insert i (y \ {i, j}))))) := by
      unfold lastTwo
      exact if_neg hz
    have e1 : (if y = x0 then 1 else 0) = 0 := if_neg fun q => hz (by rw [q]; exact t0)
    have e2 : (if y = insert i x0 then 1 else 0) = 0 := if_neg fun q =>
      hz (by rw [q]; exact t1)
    have e3 : (if y = insert j (insert i x0) then 1 else 0) = 0 := if_neg fun q =>
      hz (by rw [q]; exact t2)
    by_cases hi : i ∈ y
    · by_cases hj : j ∈ y
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + 0) := by
          rw [L, Strategy.cost_pos (d1p hi), Strategy.cost_pos (d2p hj), Strategy.cost_stop]
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_pos (d1p hi), Strategy.run_pos (d2p hj), Strategy.run_stop]
        exact r11 hi hj
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + 0) := by
          rw [L, Strategy.cost_pos (d1p hi), Strategy.cost_neg (d2n hj), Strategy.cost_stop]
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_pos (d1p hi), Strategy.run_neg (d2n hj), Strategy.run_stop]
        exact r10 hi hj
    · by_cases hj : j ∈ y
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + 0) := by
          rw [L, Strategy.cost_neg (d1n hi), Strategy.cost_pos (d2p hj), Strategy.cost_stop]
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_neg (d1n hi), Strategy.run_pos (d2p hj), Strategy.run_stop]
        exact r01 hi hj
      · have c : (lastTwo i j x0 (y \ {i, j})).cost y = 1 + (1 + 0) := by
          rw [L, Strategy.cost_neg (d1n hi), Strategy.cost_neg (d2n hj), Strategy.cost_stop]
        refine ⟨?_, by omega⟩
        rw [L, Strategy.run_neg (d1n hi), Strategy.run_neg (d2n hj), Strategy.run_stop]
        exact r00 hi hj

/-- The strategy that beats one-by-one testing when the rule fails at `i`, `j`, `x0`. -/
noncomputable def better (i j : α) (x0 : Finset α) : Strategy α :=
  askAll ((Finset.univ : Finset α) \ {i, j}).toList (lastTwo i j x0) ∅

theorem better_spec {i j : α} (x0 : Finset α) (hi0 : i ∉ x0) (hj0 : j ∉ x0) (hij : i ≠ j)
    (y : Finset α) :
    (better i j x0).run y = y ∧
    (better i j x0).cost y + (if y = x0 then 1 else 0) =
      Fintype.card α + (if y = insert i x0 then 1 else 0) +
        (if y = insert j (insert i x0) then 1 else 0) := by
  have h := askAll_spec (lastTwo i j x0) y ((Finset.univ : Finset α) \ {i, j}).toList ∅
  have hacc : (∅ : Finset α) ∪ (((Finset.univ : Finset α) \ {i, j}).toList.toFinset.filter
      (fun b => b ∈ y)) = y \ {i, j} := by
    rw [Finset.toList_toFinset]
    ext b
    simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    exact and_comm
  rw [hacc, Finset.length_toList] at h
  have hc : ((Finset.univ : Finset α) \ {i, j}).card + 2 = Fintype.card α := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({i, j} : Finset α))
    rw [Finset.card_pair hij, Finset.card_univ] at h1
    exact h1
  have hs := lastTwo_spec x0 hi0 hj0 hij y
  unfold better
  refine ⟨h.1.trans hs.1, ?_⟩
  have h2 := h.2
  have h3 := hs.2
  omega

/-- The pair rule: once everybody else's status is known, "both healthy" is at most as likely as
"`i` is infected". -/
def PairRule (μ : Finset α → ℝ) : Prop :=
  ∀ i j x, i ≠ j → i ∉ x → j ∉ x → μ x ≤ μ (insert i x) + μ (insert j (insert i x))

theorem expected_better (μ : Finset α → ℝ) (hsum : ∑ x, μ x = 1) {i j : α} (x0 : Finset α)
    (hi0 : i ∉ x0) (hj0 : j ∉ x0) (hij : i ≠ j) :
    expected μ (better i j x0) =
      (Fintype.card α : ℝ) + μ (insert i x0) + μ (insert j (insert i x0)) - μ x0 := by
  have hcost : ∀ y, μ y * ((better i j x0).cost y : ℝ) =
      μ y * (Fintype.card α : ℝ) + (if y = insert i x0 then μ y else 0) +
        (if y = insert j (insert i x0) then μ y else 0) - (if y = x0 then μ y else 0) := by
    intro y
    have h := (better_spec x0 hi0 hj0 hij y).2
    have hR : ((better i j x0).cost y : ℝ) + (if y = x0 then (1 : ℝ) else 0) =
        (Fintype.card α : ℝ) + (if y = insert i x0 then (1 : ℝ) else 0) +
          (if y = insert j (insert i x0) then (1 : ℝ) else 0) := by
      have h' := congrArg (fun t : ℕ => (t : ℝ)) h
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h'
      exact h'
    have h1 : (if y = x0 then μ y else 0) = μ y * (if y = x0 then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    have h2 : (if y = insert i x0 then μ y else 0) =
        μ y * (if y = insert i x0 then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    have h3 : (if y = insert j (insert i x0) then μ y else 0) =
        μ y * (if y = insert j (insert i x0) then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    rw [h1, h2, h3]
    have h4 := congrArg (fun t : ℝ => μ y * t) hR
    simp only [mul_add] at h4
    linarith
  unfold expected
  rw [Finset.sum_congr rfl fun y _ => hcost y]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **Theorem 2.** One-by-one testing (`Fintype.card α` tests) is optimal among all correct
strategies if and only if the pair rule holds. -/
theorem pooling_useless_iff (μ : Finset α → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) :
    (∀ T : Strategy α, T.Correct → (Fintype.card α : ℝ) ≤ expected μ T) ↔ PairRule μ := by
  constructor
  · intro h i j x hij hi hj
    have h1 := h (better i j x) (fun y => (better_spec x hi hj hij y).1)
    rw [expected_better μ hsum x hi hj hij] at h1
    linarith
  · intro h T hT
    have h1 := lower_bound μ (fun _ _ => 0) hμ hsum (fun _ _ => le_refl _)
      (fun i j x hij hi hj => by
        have := h i j x hij hi hj
        linarith) T hT
    simp only [Finset.sum_const_zero, add_zero] at h1
    exact h1

/-! ## 7. Symmetric laws, and Ungar's cutoff -/

theorem card_ins {a : α} {s : Finset α} (h : a ∉ s) : (insert a s).card = s.card + 1 := by
  first
    | exact Finset.card_insert_of_notMem h
    | exact Finset.card_insert_of_not_mem h
    | simp [h]

theorem exists_out {x : Finset α} (h : x.card < Fintype.card α) : ∃ a, a ∉ x := by
  by_contra hc
  have hx : x = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun a => ?_
    by_contra ha
    exact hc ⟨a, ha⟩
  rw [hx, Finset.card_univ] at h
  exact lt_irrefl _ h

theorem exists_card : ∀ m : ℕ, m ≤ Fintype.card α → ∃ x : Finset α, x.card = m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, Finset.card_empty⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hx⟩ := ih (by omega)
    obtain ⟨a, ha⟩ := exists_out (x := x) (by omega)
    exact ⟨insert a x, by rw [card_ins ha, hx]⟩

/-- For exchangeable infections the pair rule is a Fibonacci-type inequality. -/
theorem exchangeable_rule (w : ℕ → ℝ) :
    PairRule (fun x : Finset α => w x.card) ↔
      ∀ m, m + 2 ≤ Fintype.card α → w m ≤ w (m + 1) + w (m + 2) := by
  constructor
  · intro h m hm
    obtain ⟨x, hx⟩ := exists_card (α := α) m (by omega)
    obtain ⟨i, hi⟩ := exists_out (x := x) (by omega)
    have c1 : (insert i x).card = m + 1 := by rw [card_ins hi, hx]
    obtain ⟨j, hj⟩ := exists_out (x := insert i x) (by omega)
    have c2 : (insert j (insert i x)).card = m + 2 := by rw [card_ins hj, c1]
    have hij : i ≠ j := by
      intro e
      apply hj
      rw [← e]
      exact Finset.mem_insert_self _ _
    have hjx : j ∉ x := fun q => hj (Finset.mem_insert_of_mem q)
    have h1 : w x.card ≤ w (insert i x).card + w (insert j (insert i x)).card :=
      h i j x hij hi hjx
    rw [hx, c1, c2] at h1
    exact h1
  · intro h i j x hij hi hj
    have hj' : j ∉ insert i x := by
      intro q
      rcases Finset.mem_insert.mp q with r | r
      · exact hij r.symm
      · exact hj r
    have c1 : (insert i x).card = x.card + 1 := card_ins hi
    have c2 : (insert j (insert i x)).card = x.card + 2 := by rw [card_ins hj', c1]
    have hle := Finset.card_le_univ (insert j (insert i x))
    show w x.card ≤ w (insert i x).card + w (insert j (insert i x)).card
    rw [c1, c2]
    exact h _ (by omega)

theorem ungar_key {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (m k : ℕ) :
    p ^ m * q ^ (k + 2) ≤ p ^ (m + 1) * q ^ (k + 1) + p ^ (m + 2) * q ^ k ↔ q ^ 2 ≤ p := by
  have e : p ^ (m + 1) * q ^ (k + 1) + p ^ (m + 2) * q ^ k - p ^ m * q ^ (k + 2) =
      p ^ m * q ^ k * (p * (p + q) - q ^ 2) := by ring
  rw [hpq, mul_one] at e
  have hpos : 0 < p ^ m * q ^ k := mul_pos (pow_pos hp m) (pow_pos hq k)
  constructor
  · intro h
    by_contra hc
    have hneg : p - q ^ 2 < 0 := by linarith [not_le.mp hc]
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith
  · intro h
    have := mul_nonneg hpos.le (sub_nonneg.mpr h)
    linarith

/-- **Ungar's cutoff (1960)**, recovered from the pair rule: for equal independent risks `p`,
one-by-one testing is optimal if and only if `q ^ 2 ≤ p`, where `q = 1 - p`. -/
theorem ungar_cutoff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hn : 2 ≤ Fintype.card α) :
    (∀ T : Strategy α, T.Correct → (Fintype.card α : ℝ) ≤
      expected (fun x => p ^ x.card * q ^ (Fintype.card α - x.card)) T) ↔ q ^ 2 ≤ p := by
  have hnn : ∀ x : Finset α, 0 ≤ p ^ x.card * q ^ (Fintype.card α - x.card) := fun x =>
    mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq.le _)
  have hsum : ∑ x : Finset α, p ^ x.card * q ^ (Fintype.card α - x.card) = 1 := by
    rw [Fintype.sum_pow_mul_eq_add_pow, hpq, one_pow]
  refine (pooling_useless_iff _ hnn hsum).trans ?_
  refine (exchangeable_rule (α := α)
    (fun m => p ^ m * q ^ (Fintype.card α - m))).trans ?_
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    have h0 : p ^ 0 * q ^ (Fintype.card α - 0) ≤
        p ^ (0 + 1) * q ^ (Fintype.card α - (0 + 1)) +
          p ^ (0 + 2) * q ^ (Fintype.card α - (0 + 2)) := h 0 (by omega)
    have a0 : Fintype.card α - 0 = k + 2 := by omega
    have a1 : Fintype.card α - (0 + 1) = k + 1 := by omega
    have a2 : Fintype.card α - (0 + 2) = k := by omega
    rw [a0, a1, a2] at h0
    exact (ungar_key hp hq hpq 0 k).mp h0
  · intro h m hm
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have a0 : Fintype.card α - m = k + 2 := by omega
    have a1 : Fintype.card α - (m + 1) = k + 1 := by omega
    have a2 : Fintype.card α - (m + 2) = k := by omega
    show p ^ m * q ^ (Fintype.card α - m) ≤
      p ^ (m + 1) * q ^ (Fintype.card α - (m + 1)) +
        p ^ (m + 2) * q ^ (Fintype.card α - (m + 2))
    rw [a0, a1, a2]
    exact (ungar_key hp hq hpq m k).mpr h

end Main

end PooledTesting

#print axioms PooledTesting.saving_bound
#print axioms PooledTesting.pooling_useless_iff
#print axioms PooledTesting.exchangeable_rule
#print axioms PooledTesting.ungar_cutoff
EOF
perl -pi -e 's/absurd q \(Finset\.notMem_empty_aux (i\x27|a)\)/by simp [Ask.items] at q/g' "$F"
cd "$HOME/.euclid/EuclidLean" || exit 1
S=$(date +%s)
( ulimit -t 900; lake env lean -M 8000 "$F" ) > "$D/run.log" 2>&1; RC=$?
cat "$D/run.log"; echo "exit code: $RC   seconds: $(( $(date +%s) - S ))"
if [ "$RC" -eq 0 ] && ! grep -qE "error|sorryAx" "$D/run.log"; then echo "PASS: every theorem checked"; else echo "FAIL: paste $D/run.log back to me"; fi
