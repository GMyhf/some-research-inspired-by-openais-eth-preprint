import Paper7.AlgebraPermissionAtomicCarry

/-! Complete atomic-word normal form on independent native inputs,
with arbitrary lifted words and arbitrarily many conditional low-bit tests. -/
namespace Paper7.AtomicNormal
open Finset FinitePrecision AtomicSpan AtomicHistory AtomicProgram AtomicMobius AtomicLiterals AtomicCarry AtomicNecessity
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ} {L:List ℕ} {D:Set (Cube w)} {p:ℕ}

theorem term (s:Cube w) (z:Word p) (hp:0<p) (h:2^min p (mu L.sum c s)∣z.val):
    Build w c D L p (fun x=>if s⊆x then z else 0):=by
  by_cases small:mu L.sum c s<p
  · rw [min_eq_right small.le] at h
    obtain ⟨k,hk⟩:=h
    have part:=monomial (c:=c) (D:=D) (L:=L) s p hp
    have amount:((2^mu L.sum c s*k:ℕ):Word p)=z:=by rw [←hk,ZMod.natCast_zmod_val]
    apply (part.mul (.const _ _ _ hp (k:Word p))).agree
    intro x _
    by_cases live:s⊆x
    · simpa [flag,live] using amount
    · simp [flag,live]
  · rw [min_eq_left (Nat.le_of_not_gt small)] at h
    have zero:z=0:=by
      have bound:=ZMod.val_lt z
      by_contra nonzero
      have value:z.val≠0:=by intro hz;apply nonzero;rw [←ZMod.natCast_zmod_val z,hz,Nat.cast_zero]
      exact bound.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero value) h)
    simpa [zero] using Build.const (w:=w) (c:=c) D L p hp (0:Word p)

def table (l:List (Cube w×Word p)) (x:Cube w):Word p:=
  (l.map (fun row=>if row.1⊆x then row.2 else 0)).sum

theorem sparse (l:List (Cube w×Word p)) (hp:0<p)
    (h:∀row∈l,2^min p (mu L.sum c row.1)∣row.2.val):
    Build w c D L p (table l):=by
  induction l with
  | nil=>simpa [table] using Build.const (w:=w) (c:=c) D L p hp (0:Word p)
  | cons row l ih=>
    exact (term row.1 row.2 hp (h row (by simp))).add (ih (fun r hr=>h r (by simp [hr])))

theorem sufficient [Fintype I] {f:Cube w→Word p} (hp:0<p) (h:Normal L.sum c f):
    Build w c D L p f:=by
  classical
  have all (s:Finset (Cube w)):Build w c D L p
      (fun x=>∑t∈s,if t⊆x then coeff f t else 0):=by
    induction s using Finset.induction_on with
    | empty=>simpa using Build.const (w:=w) (c:=c) D L p hp (0:Word p)
    | @insert t s ht ih=>simpa only [Finset.sum_insert ht] using (term t _ hp (h t)).add ih
  apply (all univ).agree
  intro x _
  have same:(univ.filter (fun t:Cube w=>t⊆x))=x.powerset:=by ext;simp
  rw [←Finset.sum_filter,same]
  exact congrFun (reconstruction f) x

theorem original [Fintype I] (c:ℕ) (L:List ℕ) (p:ℕ) (hp:0<p) (f:Cube w→Word p):
    Build w c Set.univ L p f ↔ ∀s,2^min p (mu L.sum c s)∣(coeff f s).val:=
  ⟨AtomicNecessity.full,sufficient hp⟩

theorem independent [Fintype I] (c:ℕ) (L:List ℕ) (p:ℕ) (hp:0<p) (f:((i:I)→Word (w i))→Word p):
    Build w c Set.univ L p (fun x=>f (box w x)) ↔
      ∀s,2^min p (mu L.sum c s)∣(coeff (fun x=>f (box w x)) s).val:=
  original c L p hp _

#print axioms sparse
#print axioms original
#print axioms independent
end Paper7.AtomicNormal
