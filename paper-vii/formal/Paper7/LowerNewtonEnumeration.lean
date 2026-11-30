import Paper7.LowerNewtonOriginal
import Paper7.FinitePrecisionObservable
import Mathlib.Data.List.OfFn

/-! Bounded-coordinate DFS for an additive lower set. Each tested child incurs
a comparison; accepted children also incur their actual recursion and one
coordinate-cons per returned node. No ambient Cartesian product is constructed. -/

namespace Paper7.LowerNewton.Enumeration

open Paper7.FinitePrecision
open scoped BigOperators

structure Search (α : Type) where
  rows : List α
  steps : ℕ

def gather (f : Fin n → Search α) : Search α :=
  let children := List.ofFn f
  ⟨children.flatMap Search.rows, 1+(children.map Search.steps).sum⟩

theorem gather_member {f : Fin n → Search α} {x : α} :
    x∈(gather f).rows ↔ ∃ i, x∈(f i).rows := by
  simp [gather, List.mem_flatMap,List.mem_ofFn]

theorem gather_length (f : Fin n → Search α) :
    (gather f).rows.length=∑ i, (f i).rows.length := by
  simp [gather,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem gather_steps (f : Fin n → Search α) :
    (gather f).steps=1+∑ i, (f i).steps := by
  simp [gather,List.map_ofFn,List.sum_ofFn,Function.comp_def]

abbrev Charge {r : ℕ} (cap : Fin r → ℕ) := (i : Fin r) → Fin (cap i+1) → ℕ

def fork {cap : Fin (r+1) → ℕ} (a : Fin (cap 0+1)) (v p : ℕ)
    (child : ℕ → Search (ClosedBox (Fin.tail cap))) : Search (ClosedBox cap) :=
  if v<p then
    let c := child (p-v)
    ⟨c.rows.map (Fin.cons a),1+c.rows.length+c.steps⟩
  else ⟨[],1⟩

theorem fork_member {cap : Fin (r+1) → ℕ} (a : Fin (cap 0+1)) (v p : ℕ)
    (child : ℕ → Search (ClosedBox (Fin.tail cap))) (x : ClosedBox cap) :
    x∈(fork a v p child).rows ↔ x 0=a ∧ v<p ∧ Fin.tail x∈(child (p-v)).rows := by
  by_cases h : v<p
  · unfold fork
    rw [if_pos h]
    simp only [List.mem_map,h,true_and]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Fin.cons_zero _ _, by simpa only [Fin.tail_cons] using ht⟩
    · rintro ⟨hx,ht⟩
      exact ⟨Fin.tail x,ht,by rw [←hx, Fin.cons_self_tail]⟩
  · simp [fork,h]

def scan : (r : ℕ) → (cap : Fin r → ℕ) → Charge cap → ℕ → Search (ClosedBox cap)
  | 0, _, _, p => if 0<p then ⟨[fun i => i.elim0],1⟩ else ⟨[],1⟩
  | r+1, cap, g, p => gather fun a =>
      fork a (g 0 a) p (scan r (Fin.tail cap) (fun i => g i.succ))

theorem admitted (r : ℕ) (cap : Fin r → ℕ) (g : Charge cap) (p : ℕ) (x : ClosedBox cap) :
    x∈(scan r cap g p).rows ↔ (∑ i, g i (x i))<p := by
  induction r generalizing p with
  | zero =>
    have h : x=(fun i => i.elim0) := funext fun i => i.elim0
    subst x
    by_cases h : 0<p <;> simp [scan,h]
  | succ r ih =>
    rw [scan,gather_member,Fin.sum_univ_succ]
    simp only [fork_member]
    constructor
    · rintro ⟨a,ha,ok,rec⟩
      subst a
      have t := (ih _ _ _ _).mp rec
      change (∑ i : Fin r, g i.succ (x i.succ)) < p - g 0 (x 0) at t
      omega
    · intro h
      refine ⟨x 0,rfl,by omega,(ih _ _ _ _).mpr ?_⟩
      change (∑ i : Fin r, g i.succ (x i.succ)) < p - g 0 (x 0)
      omega

def Earlier {cap : Fin r → ℕ} (x y : ClosedBox cap) : Prop := ¬ ∀ i, y i≤x i

theorem ordered (r : ℕ) (cap : Fin r → ℕ) (g : Charge cap) (p : ℕ) :
    (scan r cap g p).rows.Pairwise Earlier := by
  induction r generalizing p with
  | zero => by_cases h : 0<p <;> simp [scan,h]
  | succ r ih =>
    simp only [scan,gather,List.pairwise_flatMap]
    constructor
    · intro c hc
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hc
      by_cases ok : g 0 a < p
      · simp only [fork,if_pos ok,List.pairwise_map]
        apply (ih (Fin.tail cap) (fun i => g i.succ) (p-g 0 a)).imp
        intro x y t reverse
        exact t fun i => reverse i.succ
      · simp [fork,ok]
    · rw [List.pairwise_ofFn]
      intro i j hj x hx y hy reverse
      rw [fork_member] at hx hy
      have bad := reverse 0
      rw [hx.1,hy.1] at bad
      exact (not_le_of_gt hj) bad

theorem positive (r : ℕ) (cap : Fin r → ℕ) (g : Charge cap) (zero : ∀i, g i 0=0)
    (p : ℕ) (hp : 0<p) : 0<(scan r cap g p).rows.length := by
  have h := (admitted r cap g p (fun _ => 0)).mpr (by simpa [zero] using hp)
  exact List.length_pos_of_mem h

theorem scan_cost (r : ℕ) (cap : Fin r → ℕ) (g : Charge cap) (zero : ∀i, g i 0=0)
    (M : ℕ) (bound : ∀i, cap i≤M) (p : ℕ) (hp : 0<p) :
    (scan r cap g p).steps ≤ (r+1)*(M+3)*(scan r cap g p).rows.length := by
  induction r generalizing p with
  | zero => simp [scan,hp]
  | succ r ih =>
    let child := scan r (Fin.tail cap) (fun i => g i.succ)
    let f := fun a => fork a (g 0 a) p child
    have one (a : Fin (cap 0+1)) :
        (f a).steps ≤ 1+(1+(r+1)*(M+3))*(f a).rows.length := by
      by_cases h : g 0 a<p
      · have recursive := ih (Fin.tail cap) (fun i => g i.succ) (fun i => zero i.succ)
          (fun i => bound i.succ) (p-g 0 a) (by omega)
        change (child (p-g 0 a)).steps ≤ (r+1)*(M+3)*(child (p-g 0 a)).rows.length at recursive
        simp only [f,fork,if_pos h,List.length_map]
        nlinarith
      · simp [f,fork,h]
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => one a)
    let count := (gather f).rows.length
    have total : (∑ i, (f i).steps) ≤ cap 0+1+(1+(r+1)*(M+3))*count := by
      simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one,← Finset.mul_sum, count, gather_length] using all
    have good : 0<count := positive (r+1) cap g zero p hp
    have first := bound 0
    change (gather f).steps ≤ (r+1+1)*(M+3)*count
    rw [gather_steps]
    nlinarith [Nat.mul_le_mul_left (M+2) (show 1≤count by omega)]

end Paper7.LowerNewton.Enumeration

#print axioms Paper7.LowerNewton.Enumeration.admitted
#print axioms Paper7.LowerNewton.Enumeration.ordered
#print axioms Paper7.LowerNewton.Enumeration.scan_cost
