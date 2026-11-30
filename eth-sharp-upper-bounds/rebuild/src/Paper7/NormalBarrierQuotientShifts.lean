import Paper7.NormalBarrierQuotientSpectrum
import Mathlib.Logic.Equiv.Fin.Basic

/-! Compare shifted truth tables by ordinary Boolean queries.
Both loops stop at their first decisive result. The explicit order of
the binary cube is built from the head bit and the remaining index. -/

namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices

def pairHead (n : ℕ) : (F × X n) ≃ X (n+1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0,x ∘ Fin.succ)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

def numbered : (n : ℕ) → Fin (2^n) ≃ X n
  | 0 => {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun i => Fin.ext (by have := i.isLt; simp only [pow_zero] at this; omega)
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | n+1 =>
    (finCongr (pow_succ' 2 n)).trans <|
      finProdFinEquiv.symm.trans <|
      ((Equiv.refl (Fin 2)).prodCongr (numbered n)).trans (pairHead n)

def order (k : ℕ) := (finCongr (card_cube k)).trans (numbered k)

def compare (C : X w → Bool) (T : X k →ₗ[F] X w) (x : X w) (a : X k) : List (X k) → Bool × ℕ
  | [] => (true,0)
  | z::zs =>
    if C (T (z+a))=C (T z+x) then
      let next := compare C T x a zs
      (next.1,2+next.2)
    else (false,2)

theorem compare_exact (C : X w → Bool) (T : X k →ₗ[F] X w) (x : X w) (a : X k) (zs : List (X k)) :
    ((compare C T x a zs).1=true ↔ ∀z∈zs,C (T (z+a))=C (T z+x)) ∧
    (compare C T x a zs).2≤2*zs.length := by
  induction zs with
  | nil => exact ⟨by simp [compare],le_rfl⟩
  | cons z zs ih =>
    by_cases yes : C (T (z+a))=C (T z+x)
    · simp only [compare,yes,if_true,ih.1,List.length_cons,Nat.mul_add,Nat.mul_one]
      exact ⟨by simp only [List.forall_mem_cons,yes,true_and],by have := ih.2; omega⟩
    · simp only [compare,yes,if_false,Bool.false_eq_true,List.forall_mem_cons,false_and,List.length_cons,Nat.mul_add,Nat.mul_one]
      exact ⟨trivial,by omega⟩

def pick (C : X w → Bool) (T : X k →ₗ[F] X w) (x : X w) (zs : List (X k)) :
    List (X k) → Option (X k) × ℕ
  | [] => (none,0)
  | a::as =>
    let cmp := compare C T x a zs
    if cmp.1 then (some a,cmp.2) else
      let next := pick C T x zs as
      (next.1,cmp.2+next.2)

theorem pick_exact (C : X w → Bool) (T : X k →ₗ[F] X w) (x : X w) (as : List (X k)) :
    let zs := List.ofFn (order k)
    (pick C T x zs as).1=as.find? (fun a => (compare C T x a zs).1) ∧
    (pick C T x zs as).2≤as.length*(2*2^k) := by
  dsimp only
  induction as with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons a as ih =>
    have cap := (compare_exact C T x a (List.ofFn (order k))).2
    conv at cap => rhs; rw [List.length_ofFn,card_cube]
    by_cases on : (compare C T x a (List.ofFn (order k))).1=true
    · simp only [pick,List.find?_cons,on,if_true,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by omega⟩
    · have off := Bool.eq_false_iff.mpr on
      simp only [pick,List.find?_cons,off,Bool.false_eq_true,if_false,ih.1,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by have := ih.2; omega⟩

def oneColumn (C : X w → Bool) (T : X k →ₗ[F] X w) (x : X w) : X k × ℕ :=
  let pts := List.ofFn (order k)
  let res := pick C T x pts pts
  (res.1.getD 0,res.2)

theorem oneColumn_exact (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T))
    (x : X w) : signature C T (oneColumn C T x).1=quotient C x ∧
    (oneColumn C T x).2≤2*(2^k)^2 := by
  obtain ⟨find,cap⟩ := pick_exact C T x (List.ofFn (order k))
  have spec (a : X k) : (compare C T x a (List.ofFn (order k))).1=true ↔ matched C T x a := by
    rw [(compare_exact ..).1]
    exact ⟨fun all z => all z (List.mem_ofFn.mpr ((order k).surjective z)),fun all z _ => all z⟩
  constructor
  · dsimp only [oneColumn]
    rw [find]
    cases eq : (List.ofFn (order k)).find? (fun a => (compare C T x a (List.ofFn (order k))).1) with
    | none =>
      obtain ⟨a,good⟩ := onto (quotient C x)
      have bad := List.find?_eq_none.mp eq a (List.mem_ofFn.mpr ((order k).surjective a))
      have yes := (spec a).mpr ((matched_iff C T onto x a).mpr good)
      rw [yes] at bad
      contradiction
    | some a =>
      have yes := List.find?_some eq
      exact (matched_iff C T onto x a).mp ((spec _).mp yes)
  · conv at cap => rhs; rw [List.length_ofFn,card_cube]
    exact cap.trans_eq (by ring)

def unit (i : Fin w) : X w := fun j => if i=j then 1 else 0

theorem unit_eq (i : Fin w) : unit i=Pi.basisFun F (Fin w) i := by
  funext j
  simp [unit,Pi.basisFun_apply,Pi.single_apply,eq_comm]

def columns (C : X w → Bool) (T : X k →ₗ[F] X w) := Vector.ofFn (fun i : Fin w =>
  oneColumn C T (unit i))

def lift (C : X w → Bool) (T : X k →ₗ[F] X w) : X w →ₗ[F] X k :=
  LinearMap.pi (fun j => BinaryBasis.form (BinaryBasis.packed (fun i : Fin w => ((columns C T)[i.val]'i.isLt).1 j)))

theorem lift_exact (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T)) :
    (signature C T).comp (lift C T)=quotient C := by
  apply (Pi.basisFun F (Fin w)).ext
  intro i
  have eq : lift C T (Pi.basisFun F (Fin w) i)=(oneColumn C T (unit i)).1 := by
    funext j
    change BinaryBasis.form (BinaryBasis.packed _) (Pi.basisFun F (Fin w) i)=_
    rw [BinaryBasis.unit_value,BinaryBasis.entry_packed]
    simp only [columns,Vector.getElem_ofFn]
  rw [LinearMap.comp_apply,eq,←unit_eq]
  exact (oneColumn_exact C T onto (unit i)).1

theorem column_cost (C : X w → Bool) (T : X k →ₗ[F] X w) (onto : Function.Surjective (signature C T)) :
    (∑i : Fin w,((columns C T)[i.val]'i.isLt).2)≤w*(2*(2^k)^2) := by
  calc
    _ ≤ ∑_i : Fin w,2*(2^k)^2 := Finset.sum_le_sum (fun i _ => by
      simpa only [columns,Vector.getElem_ofFn] using (oneColumn_exact C T onto (unit i)).2)
    _ = _ := by simp

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.lift_exact
#print axioms Paper7.NormalBarrier.QuotientRecovery.column_cost
