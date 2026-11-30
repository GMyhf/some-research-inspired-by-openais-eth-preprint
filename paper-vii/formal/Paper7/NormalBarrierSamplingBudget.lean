import Paper7.NormalBarrierSampling
import Mathlib.Data.Nat.Log

/-! Independent finite rejection tapes, their exact conditional fibers,
and the original worst-case draw budget ceil(log2(8w+8)). -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling
open scoped BigOperators
variable {K : Type*} [Zero K] [DecidableEq K] [Fintype K]
abbrev Seed (w r : ℕ) := Fin w→Fin r→K
def failed (w r : ℕ) : Finset (Seed (K:=K) w r) :=
  Finset.univ.filter (fun x=>∃i,first (x i)=none)
def drawBudget (w : ℕ) := Nat.clog 2 (8*w+8)

theorem failure_bound (w r : ℕ) :
    (failed (K:=K) w r).card*(Fintype.card K)^r≤w*((Fintype.card K)^r)^w := by
  classical
  let A:=Fin r→K
  let q:=Fintype.card A
  let bad:=fun i:Fin w=>(Finset.univ:Finset (Fin w→A)).filter (fun x=>x i=fun _=>0)
  have cnt (i:Fin w):(bad i).card=q^(w-1) := by
    have h:=Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ:Finset A) i
      (Finset.mem_univ (fun _ : Fin r=> (0:K)))
    simpa [bad,q] using h
  have union:failed (K:=K) w r=Finset.univ.biUnion bad := by
    ext x;simp only [failed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,bad]
    constructor
    · rintro ⟨i,hi⟩;exact ⟨i,funext ((failure _).mp hi)⟩
    · rintro ⟨i,hi⟩;exact ⟨i,(failure _).mpr (fun j=>congrFun hi j)⟩
  have bound:(failed (K:=K) w r).card≤w*q^(w-1) := by
    rw [union];apply Finset.card_biUnion_le.trans
    simp only [cnt,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul];rfl
  have value:q=(Fintype.card K)^r:=by simp [q,A]
  by_cases h:w=0
  · subst w;simp [failed]
  · have plus:w-1+1=w:=by omega
    calc
      _ ≤(w*q^(w-1))*q := by rw [←value];exact Nat.mul_le_mul_right _ bound
      _ =w*q^w := by rw [Nat.mul_assoc,←pow_succ,plus]
      _ =_ := by rw [value]

theorem bounded_failure (w : ℕ) (q:2≤Fintype.card K) :
    8*(failed (K:=K) w (drawBudget w)).card≤Fintype.card (Seed (K:=K) w (drawBudget w)) := by
  let Q:=(Fintype.card K)^drawBudget w
  have budget:8*w+8≤Q := (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_left q _)
  have base:=failure_bound (K:=K) w (drawBudget w)
  change (failed (K:=K) w (drawBudget w)).card*Q≤w*Q^w at base
  have lifted:=Nat.mul_le_mul_left 8 base
  have coefficient:8*w≤Q:=by omega
  have smaller:8*(failed (K:=K) w (drawBudget w)).card*Q≤Q^w*Q := by
    calc
      _ ≤(8*w)*Q^w := by nlinarith only [lifted]
      _ ≤Q*Q^w := Nat.mul_le_mul_right _ coefficient
      _ =_ := Nat.mul_comm _ _
  have positive:0<Q:=by unfold Q;exact Nat.pow_pos (by omega)
  have finish:=Nat.le_of_mul_le_mul_right smaller positive
  simpa only [Seed,Fintype.card_fun,Fintype.card_fin] using finish

abbrev jointFiber {w r : ℕ} (z : Fin w→K) :=
  {x : Seed (K:=K) w r // ∀i,first (x i)=some (z i)}

def separate {w r : ℕ} (z : Fin w→K) : jointFiber (r:=r) z≃(∀i,fiber (r:=r) (z i)) where
  toFun x i:=⟨x.val i,x.property i⟩
  invFun x:=⟨fun i=>(x i).val,fun i=>(x i).property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem independent_uniform {w r : ℕ} (a b : Fin w→K) (ha:∀i,a i≠0) (hb:∀i,b i≠0) :
    Fintype.card (jointFiber (r:=r) a)=Fintype.card (jointFiber (r:=r) b) := by
  rw [Fintype.card_congr (separate a),Fintype.card_congr (separate b),Fintype.card_pi,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _=>uniform _ _ (ha i) (hb i))

theorem positive_fibers {w r : ℕ} (h:0<r) (z:Fin w→K) (nz:∀i,z i≠0) :
    0<Fintype.card (jointFiber (r:=r) z) := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  let tape:Seed (K:=K) w (r+1):=fun i=>Fin.cons (z i) (fun _=>0)
  have good:∀i,first (tape i)=some (z i):=fun i=>by simp [tape,first,nz i]
  exact Fintype.card_pos_iff.mpr ⟨⟨tape,good⟩⟩

omit [Zero K] [DecidableEq K] in
theorem finite_bits (w r e : ℕ) (chart : (Fin e→Bool)≃K) :
    Fintype.card (Seed (K:=K) w r)=2^(w*r*e) := by
  have size:Fintype.card K=2^e:=by rw [←Fintype.card_congr chart];simp
  simp only [Seed,Fintype.card_fun,Fintype.card_fin,size]
  rw [←pow_mul,←pow_mul]
  congr 1;ring

end Paper7.NormalBarrier.Sampling
#print axioms Paper7.NormalBarrier.Sampling.bounded_failure
#print axioms Paper7.NormalBarrier.Sampling.independent_uniform
#print axioms Paper7.NormalBarrier.Sampling.finite_bits
