import Paper7.AlgebraPermissionExponentialMean
import Mathlib.GroupTheory.Perm.Fin

/-! When exposing a uniform permutation, couple two possible images of
the next vertex by a single transposition of the remaining labels. -/

namespace Paper7.PermissionPermCoupling

open Equiv Equiv.Perm Finset PermissionExponentialMean
open scoped Classical BigOperators

variable {n:ℕ}
def lift (p:Fin (n+1)) (s:Perm (Fin n)) : Perm (Fin (n+1)) := decomposeFin.symm (p,s)

theorem head (s:Perm (Fin (n+1))) : (decomposeFin s).1=s 0 := by
  have h := decomposeFin_symm_apply_zero (decomposeFin s).1 (decomposeFin s).2
  simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using h.symm

theorem lift_inj (p:Fin (n+1)) : Function.Injective (lift p) :=
  fun _ _ h=>congrArg Prod.snd (decomposeFin.symm.injective h)

def exchange (p q:Fin (n+1)) (s:Perm (Fin n)) := (decomposeFin (swap p q * lift p s)).2

theorem coupled (p q:Fin (n+1)) (s:Perm (Fin n)) :
    lift q (exchange p q s)=swap p q * lift p s := by
  apply decomposeFin.injective
  rw [lift,decomposeFin.apply_symm_apply]
  apply Prod.ext
  · simp [head,Perm.mul_apply,lift]
  · rfl

def fiber (p q:Fin (n+1)) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun:=exchange p q
  invFun:=exchange q p
  left_inv s:=by
    apply lift_inj p
    rw [coupled,coupled,swap_comm q p,←mul_assoc,swap_mul_self,one_mul]
  right_inv s:=by
    apply lift_inj q
    rw [coupled,coupled,swap_comm p q,←mul_assoc,swap_mul_self,one_mul]

def label (p:Fin (n+1)) (a:Fin n) := swap 0 p a.succ

theorem label_inj (p:Fin (n+1)) : Function.Injective (label p) :=
  (swap 0 p).injective.comp (Fin.succ_injective _)

theorem tail_ne (p:Fin (n+1)) (a:Fin n) : p≠label p a := by
  change p≠swap 0 p a.succ
  rw [←swap_apply_left 0 p] at *
  intro eq
  exact (Fin.succ_ne_zero a) ((swap 0 p).injective eq).symm

theorem inherited (p:Fin (n+1)) (a b:Fin n) (s:Perm (Fin n)) :
    lift p (swap a b*s) = swap (label p a) (label p b) * lift p s := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases with
  | zero => simp only [lift,decomposeFin_symm_apply_zero,Perm.mul_apply,swap_apply_of_ne_of_ne (tail_ne p a) (tail_ne p b)]
  | succ i =>
    simp only [lift,decomposeFin_symm_apply_succ,Perm.mul_apply]
    exact (label_inj p).map_swap a b (s i)

theorem split (f:Perm (Fin (n+1))→ℝ) : avg f=avg (fun p=>avg (fun s=>f (lift p s))) := by
  have e := PermissionExponentialMean.equiv decomposeFin.symm f
  rw [←e,PermissionExponentialMean.prod]
  rfl

def bounded {m:ℕ} (f:Perm (Fin m)→ℝ) (a:ℝ) : Prop :=
  ∀p q s, |f (swap p q*s)-f s|≤a

theorem branch (f:Perm (Fin (n+1))→ℝ) (a:ℝ) (cap:bounded f a) (p:Fin (n+1)) :
    bounded (fun s=>f (lift p s)) a := by
  intro i j s
  dsimp only
  rw [inherited]
  exact cap _ _ _

theorem drift (f:Perm (Fin (n+1))→ℝ) (a:ℝ) (cap:bounded f a) (p q:Fin (n+1)) :
    |avg (fun s=>f (lift q s))-avg (fun s=>f (lift p s))|≤a := by
  let X (s:Perm (Fin n)) := f (lift q (exchange p q s))-f (lift p s)
  have each (s) : |X s|≤a := by dsimp [X];rw [coupled];exact cap _ _ _
  have mean : avg X=avg (fun s=>f (lift q s))-avg (fun s=>f (lift p s)) := by
    rw [show avg X=avg (fun s=>f (lift q (exchange p q s)))-avg (fun s=>f (lift p s)) from sub ..]
    exact congrArg (·-avg (fun s=>f (lift p s))) (PermissionExponentialMean.equiv (fiber p q) (fun s=>f (lift q s)))
  rw [←mean]
  apply abs_le.mpr
  exact ⟨(const (X:=Perm (Fin n)) (-a)).symm.le.trans (mono (fun s=>(abs_le.mp (each s)).1)),
    (mono (fun s=>(abs_le.mp (each s)).2)).trans_eq (const a)⟩

#print axioms coupled
#print axioms inherited
#print axioms drift
end Paper7.PermissionPermCoupling
