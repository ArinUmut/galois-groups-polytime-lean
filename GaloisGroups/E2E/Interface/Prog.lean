import Mathlib

/-!
# Programs with oracle queries and their cost (plan §2.2)

An algorithm of the paper is a term of `Prog Q A α`: a tree whose inner nodes are queries `q : Q`
to subroutines, answered in `A q`, and whose leaves are results. An `Oracle Q A` supplies the
answers and the cost the literature assigns to each query. `Prog.run O p` is the result of `p`
when every query is answered by `O`, and `Prog.cost O p` is the sum of the costs of the queries
asked along this run. Running times are thus oracle-call counts weighted by the per-call bounds of
the cited subroutines; local computation is charged in the same way, through primitive queries
(`Oracles.lean`). The convention for programs is that the pure parts between two queries do
constant-size bookkeeping (pattern matching, forming tuples, choosing a branch); work on data of
non-constant size goes through a query.

Main definitions and lemmas:

* `Prog`, `Oracle`, `Prog.run`, `Prog.cost`, `Prog.queries` (number of queries along the run);
  the `Monad` and `LawfulMonad` instances.
* `run_bind`, `cost_bind`, `cost_pure`, `cost_query`, `cost_ask`, `run_map`, `cost_map`.
* `cost_le_of_query_le`: if every query asked costs at most `c`, the cost is at most
  `queries * c`; `cost_mono`: cost is monotone in the per-query cost.
* loops: `run_mapM`, `cost_mapM`, `cost_mapM_le`, `cost_foldlM_le`, `cost_forIn_le` (a loop over
  `N` items costs at most `N` times the largest body cost).
* `Prog.lift`: translating queries along a map of signatures, with `run_lift`, `cost_lift`.
-/

namespace GaloisGroups.E2E

/-- Programs with oracle queries `q : Q` answered in `A q`. -/
inductive Prog (Q : Type) (A : Q → Type) (α : Type) : Type
  | pure : α → Prog Q A α
  | query : (q : Q) → (A q → Prog Q A α) → Prog Q A α

/-- An oracle: its answers and the cost the literature assigns to each query. -/
structure Oracle (Q : Type) (A : Q → Type) where
  ans : (q : Q) → A q
  cost : Q → ℕ

namespace Prog

variable {Q : Type} {A : Q → Type} {α β γ : Type}

/-- Sequential composition. -/
def bind : Prog Q A α → (α → Prog Q A β) → Prog Q A β
  | .pure a, f => f a
  | .query q k, f => .query q fun x => (k x).bind f

instance : Monad (Prog Q A) where
  pure := Prog.pure
  bind := Prog.bind

/-- The program that asks the query `q` and returns the answer. -/
def ask (q : Q) : Prog Q A (A q) := .query q Prog.pure

/-- The result of `p` when every query is answered by `O`. -/
def run (O : Oracle Q A) : Prog Q A α → α
  | .pure a => a
  | .query q k => (k (O.ans q)).run O

/-- The cost of `p` under `O`: the sum of `O.cost q` over the queries asked along the run. -/
def cost (O : Oracle Q A) : Prog Q A α → ℕ
  | .pure _ => 0
  | .query q k => O.cost q + (k (O.ans q)).cost O

/-- The number of queries asked along the run of `p` under `O`. -/
def queries (O : Oracle Q A) : Prog Q A α → ℕ
  | .pure _ => 0
  | .query q k => 1 + (k (O.ans q)).queries O

/-- Every query asked along the run of `p` under `O` satisfies `P`. -/
def AllQ (O : Oracle Q A) (P : Q → Prop) : Prog Q A α → Prop
  | .pure _ => True
  | .query q k => P q ∧ (k (O.ans q)).AllQ O P

theorem pure_eq (a : α) : (Pure.pure a : Prog Q A α) = Prog.pure a := rfl

theorem bind_eq (p : Prog Q A α) (f : α → Prog Q A β) : p >>= f = p.bind f := rfl

@[simp] theorem pure_bind' (a : α) (f : α → Prog Q A β) : (Prog.pure a).bind f = f a := rfl

@[simp] theorem query_bind (q : Q) (k : A q → Prog Q A α) (f : α → Prog Q A β) :
    (Prog.query q k).bind f = .query q fun x => (k x).bind f := rfl

theorem bind_pure' (p : Prog Q A α) : p.bind Prog.pure = p := by
  induction p with
  | pure a => rfl
  | query q k ih => simp only [query_bind, ih]

theorem bind_assoc' (p : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (p.bind f).bind g = p.bind fun x => (f x).bind g := by
  induction p with
  | pure a => rfl
  | query q k ih => simp only [query_bind, ih]

instance : LawfulMonad (Prog Q A) := LawfulMonad.mk' (Prog Q A)
  (id_map := fun p => by
    change p.bind (fun a => Prog.pure (id a)) = p
    exact bind_pure' p)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun p f g => bind_assoc' p f g)

/-! ### Run and cost -/

variable (O : Oracle Q A)

@[simp] theorem run_pure (a : α) : (Prog.pure a : Prog Q A α).run O = a := rfl

@[simp] theorem run_pure' (a : α) : (Pure.pure a : Prog Q A α).run O = a := rfl

@[simp] theorem run_query (q : Q) (k : A q → Prog Q A α) :
    (Prog.query q k).run O = (k (O.ans q)).run O := rfl

@[simp] theorem cost_pure (a : α) : (Prog.pure a : Prog Q A α).cost O = 0 := rfl

@[simp] theorem cost_pure' (a : α) : (Pure.pure a : Prog Q A α).cost O = 0 := rfl

@[simp] theorem cost_query (q : Q) (k : A q → Prog Q A α) :
    (Prog.query q k).cost O = O.cost q + (k (O.ans q)).cost O := rfl

@[simp] theorem queries_pure (a : α) : (Prog.pure a : Prog Q A α).queries O = 0 := rfl

@[simp] theorem queries_query (q : Q) (k : A q → Prog Q A α) :
    (Prog.query q k).queries O = 1 + (k (O.ans q)).queries O := rfl

@[simp] theorem run_ask (q : Q) : (ask q : Prog Q A (A q)).run O = O.ans q := rfl

@[simp] theorem cost_ask (q : Q) : (ask q : Prog Q A (A q)).cost O = O.cost q := by
  simp [ask]

@[simp] theorem queries_ask (q : Q) : (ask q : Prog Q A (A q)).queries O = 1 := by
  simp [ask]

@[simp] theorem run_bind (p : Prog Q A α) (f : α → Prog Q A β) :
    (p >>= f).run O = (f (p.run O)).run O := by
  induction p with
  | pure a => rfl
  | query q k ih => exact ih (O.ans q)

@[simp] theorem cost_bind (p : Prog Q A α) (f : α → Prog Q A β) :
    (p >>= f).cost O = p.cost O + (f (p.run O)).cost O := by
  induction p with
  | pure a => exact (Nat.zero_add _).symm
  | query q k ih =>
    change O.cost q + ((k (O.ans q)) >>= f).cost O = _
    rw [ih (O.ans q)]
    simp [Nat.add_assoc]

@[simp] theorem queries_bind (p : Prog Q A α) (f : α → Prog Q A β) :
    (p >>= f).queries O = p.queries O + (f (p.run O)).queries O := by
  induction p with
  | pure a => exact (Nat.zero_add _).symm
  | query q k ih =>
    change 1 + ((k (O.ans q)) >>= f).queries O = _
    rw [ih (O.ans q)]
    simp [Nat.add_assoc]

@[simp] theorem run_map (g : α → β) (p : Prog Q A α) : (g <$> p).run O = g (p.run O) := by
  rw [← bind_pure_comp, run_bind]
  rfl

@[simp] theorem cost_map (g : α → β) (p : Prog Q A α) : (g <$> p).cost O = p.cost O := by
  rw [← bind_pure_comp, cost_bind]
  rfl

@[simp] theorem queries_map (g : α → β) (p : Prog Q A α) :
    (g <$> p).queries O = p.queries O := by
  rw [← bind_pure_comp, queries_bind]
  rfl

theorem allQ_bind {P : Q → Prop} (p : Prog Q A α) (f : α → Prog Q A β) :
    (p >>= f).AllQ O P ↔ p.AllQ O P ∧ (f (p.run O)).AllQ O P := by
  induction p with
  | pure a => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | query q k ih =>
    change P q ∧ ((k (O.ans q)) >>= f).AllQ O P ↔ (P q ∧ (k (O.ans q)).AllQ O P) ∧ _
    rw [ih (O.ans q)]
    exact and_assoc.symm

/-- If every query asked along the run costs at most `c`, the run costs at most
`queries * c`. -/
theorem cost_le_of_query_le {c : ℕ} (p : Prog Q A α) (h : p.AllQ O fun q => O.cost q ≤ c) :
    p.cost O ≤ p.queries O * c := by
  induction p with
  | pure a => simp
  | query q k ih =>
    obtain ⟨hq, hk⟩ := h
    simp only [cost_query, queries_query, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hq (ih (O.ans q) hk)

/-- If every query costs at most `c`, the run costs at most `queries * c`. -/
theorem cost_le_of_forall_query_le {c : ℕ} (p : Prog Q A α) (h : ∀ q, O.cost q ≤ c) :
    p.cost O ≤ p.queries O * c := by
  refine cost_le_of_query_le O p ?_
  induction p with
  | pure a => trivial
  | query q k ih => exact ⟨h q, ih (O.ans q)⟩

/-- The cost is monotone in the per-query costs, for oracles with the same answers. -/
theorem cost_mono {O' : Oracle Q A} (hans : O.ans = O'.ans) (hc : ∀ q, O.cost q ≤ O'.cost q)
    (p : Prog Q A α) : p.cost O ≤ p.cost O' := by
  induction p with
  | pure a => simp
  | query q k ih =>
    simp only [cost_query]
    rw [← hans]
    exact Nat.add_le_add (hc q) (ih (O.ans q))

/-! ### Loops -/

@[simp] theorem run_mapM (f : α → Prog Q A β) (l : List α) :
    (l.mapM f).run O = l.map fun x => (f x).run O := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

theorem cost_mapM (f : α → Prog Q A β) (l : List α) :
    (l.mapM f).cost O = (l.map fun x => (f x).cost O).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

/-- A loop over `l` whose body costs at most `c` on each item costs at most `|l| * c`. -/
theorem cost_mapM_le {c : ℕ} (f : α → Prog Q A β) (l : List α)
    (h : ∀ x ∈ l, (f x).cost O ≤ c) : (l.mapM f).cost O ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, cost_bind, cost_pure', Nat.add_zero, List.length_cons,
      Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- A fold over `l` whose step costs at most `c` from every state costs at most `|l| * c`. -/
theorem cost_foldlM_le {c : ℕ} (f : β → α → Prog Q A β) (l : List α) (s : β)
    (h : ∀ s, ∀ x ∈ l, (f s x).cost O ≤ c) : (l.foldlM f s).cost O ≤ l.length * c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldlM_cons, cost_bind, List.length_cons, Nat.succ_mul]
    have h1 := h s a List.mem_cons_self
    have h2 := ih ((f s a).run O) fun s x hx => h s x (List.mem_cons_of_mem a hx)
    omega

/-- A `for` loop over `l` whose body costs at most `c` from every state costs at most
`|l| * c` (the loop may stop early). -/
theorem cost_forIn_le {c : ℕ} (l : List α) (s : β) (f : α → β → Prog Q A (ForInStep β))
    (h : ∀ s, ∀ x ∈ l, (f x s).cost O ≤ c) : (forIn l s f).cost O ≤ l.length * c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, cost_bind]
    have h1 := h s a List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul]
    cases hr : (f a s).run O with
    | done b => simp; omega
    | yield b =>
      have h2 := ih b fun s x hx => h s x (List.mem_cons_of_mem a hx)
      simp only
      omega

/-! ### Changing the signature -/

variable {Q' : Type} {A' : Q' → Type}

/-- Translate the queries of `p` along `φ : Q → Q'`, reading answers back with `ψ`. -/
def lift (φ : Q → Q') (ψ : ∀ q, A' (φ q) → A q) : Prog Q A α → Prog Q' A' α
  | .pure a => .pure a
  | .query q k => .query (φ q) fun x => (k (ψ q x)).lift φ ψ

/-- The oracle for `Q` induced by an oracle for `Q'` along `φ`, `ψ`. -/
def _root_.GaloisGroups.E2E.Oracle.comap (O' : Oracle Q' A') (φ : Q → Q')
    (ψ : ∀ q, A' (φ q) → A q) : Oracle Q A where
  ans q := ψ q (O'.ans (φ q))
  cost q := O'.cost (φ q)

theorem run_lift (O' : Oracle Q' A') (φ : Q → Q') (ψ : ∀ q, A' (φ q) → A q) (p : Prog Q A α) :
    (p.lift φ ψ).run O' = p.run (O'.comap φ ψ) := by
  induction p with
  | pure a => rfl
  | query q k ih => exact ih _

theorem cost_lift (O' : Oracle Q' A') (φ : Q → Q') (ψ : ∀ q, A' (φ q) → A q) (p : Prog Q A α) :
    (p.lift φ ψ).cost O' = p.cost (O'.comap φ ψ) := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    change O'.cost (φ q) + ((k (ψ q (O'.ans (φ q)))).lift φ ψ).cost O' = _
    rw [ih]
    rfl

end Prog

end GaloisGroups.E2E
