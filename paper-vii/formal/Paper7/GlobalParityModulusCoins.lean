import Paper7.GlobalParitySelectedFour
import Paper7.GlobalParityOrdinaryFour
import Paper7.GlobalParityTrialHeader

/-! One flat fair bit file for all candidate coefficient words followed by
four point/mask pairs. Index formulas give the precise bytes later read by
the physical selector and the query printers. -/
namespace Paper7.GlobalParityModulusCoins
open GlobalParityExactDegree GlobalParitySelectedFour GlobalParityModulusSamples
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def cut (a b : ℕ) : (Fin (a+b)→Bool) ≃ ((Fin a→Bool)×(Fin b→Bool)) where
  toFun f := (fun j=>f (j.castAdd b),fun j=>f (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv _ := funext (Fin.addCases (fun _=>Fin.append_left ..) (fun _=>Fin.append_right ..))
  right_inv _ := Prod.ext (funext (fun _=>Fin.append_left ..)) (funext (fun _=>Fin.append_right ..))

def grid (r m : ℕ) : (Fin (r*m)→Bool) ≃ (Fin r→Fin m→Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def coins (n : ℕ) := trials n*(n+1)+4*((n+1)+(n+1))

def unpack (n : ℕ) : (Fin (coins n)→Bool) ≃ (Draw n × Four n) :=
  (cut _ _).trans ((grid _ _).prodCongr ((grid _ _).trans (Equiv.arrowCongr (Equiv.refl (Fin 4)) (cut _ _))))

theorem candidate_address (n : ℕ) (i : Fin (trials n)) (j : Fin (n+1)) :
    let p : Fin (coins n) := (finProdFinEquiv (i,j)).castAdd (4*((n+1)+(n+1)))
    (∀ raw,((unpack n raw).1 i) j=raw p) ∧ p.val=(n+1)*i.val+j.val := by
  exact ⟨fun _=>rfl,Nat.add_comm ..⟩

def pairWidth (n : ℕ) := (n+1)+(n+1)

theorem point_address (n : ℕ) (i : Fin 4) (j : Fin (n+1)) :
    let p : Fin (coins n) := Fin.natAdd (trials n*(n+1)) (finProdFinEquiv (i,j.castAdd (n+1)))
    (∀ raw,((unpack n raw).2 i).1 j=raw p) ∧ p.val=trials n*(n+1)+pairWidth n*i.val+j.val := by
  refine ⟨fun _=>rfl,?_⟩
  change _+(j.val+pairWidth n*i.val)=_;omega

theorem mask_address (n : ℕ) (i : Fin 4) (j : Fin (n+1)) :
    let p : Fin (coins n) := Fin.natAdd (trials n*(n+1)) (finProdFinEquiv (i,Fin.natAdd (n+1) j))
    (∀ raw,((unpack n raw).2 i).2 j=raw p) ∧ p.val=trials n*(n+1)+pairWidth n*i.val+(n+1)+j.val := by
  refine ⟨fun _=>rfl,?_⟩
  change _+((n+1+j.val)+pairWidth n*i.val)=_;omega

theorem fair_acceptance (V : Verifier) (x : Input) (n : ℕ) (sat : ∃ u : Fin n→Bool,Accepts V.decider (pair x u)) :
    (1-Real.exp (-4))*(1-(3/4:ℝ)^4) ≤
      (Fintype.card {raw : Fin (coins n)→Bool // accepts (GlobalParityOrdinary.S V x n) (unpack n raw).1 (unpack n raw).2}:ℝ)/2^(coins n) := by
  let S:=GlobalParityOrdinary.S V x n
  let pred : Draw n × Four n → Prop := fun p=>accepts S p.1 p.2
  let e:=unpack n
  let sub : {u : Fin (coins n)→Bool // pred (e u)} ≃ {p : Draw n × Four n // pred p} :=
    Equiv.subtypeEquiv e (p:=fun u=>pred (e u)) (q:=pred) (fun _=>Iff.rfl)
  have denom : Fintype.card (Draw n × Four n)=2^(coins n) := by rw [←Fintype.card_congr (unpack n)];simp
  have yes:=joint_bound S ((GlobalParityOrdinary.support_present V x n).mpr sat) (by rw [pow_succ];omega : 2*2^n≤2^(n+1))
  rw [denom,Nat.cast_pow,Nat.cast_ofNat] at yes
  exact (congrArg (fun q:ℕ=>(q:ℝ)/2^(coins n)) (Fintype.card_congr sub)).symm ▸ yes

theorem bound (n : ℕ) : coins n≤8*(n+1)*(n+1)+8*(n+1) := by
  unfold coins trials; split <;> omega

#print axioms fair_acceptance
end Paper7.GlobalParityModulusCoins
