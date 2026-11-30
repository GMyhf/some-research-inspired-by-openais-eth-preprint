import Paper7.GlobalParityModulusCoins

/-! Splitting a fixed standard witness into a tuple and a dependent
mask array preserves exactly the sum over each accepted outer tuple.
The mask length equality is used explicitly, including zero widths. -/
noncomputable section
namespace Paper7.NativeValueOracle
open scoped BigOperators

theorem joint_sum {R K:Type*} [CommSemiring R] [CommSemiring K] (φ:R→+*K) (t n:ℕ)
    (M:(Fin t→Bool)→ℕ) (h:∀x,M x=n) (f:(x:Fin t→Bool)→(Fin (M x)→Bool)→R) (good:(Fin t→Bool)→Bool):
    (φ (∑w:Fin (t+n)→Bool,let p:=GlobalParityModulusCoins.cut t n w
        if good p.1 then f p.1 (fun i=>p.2 (i.cast (h p.1))) else 0))=
      ∑x:Fin t→Bool,if good x then φ (∑y,f x y) else 0:=by
  classical
  let e:=GlobalParityModulusCoins.cut t n
  let z:((Fin t→Bool)×(Fin n→Bool))→R:=fun p=>if good p.1 then f p.1 (fun i=>p.2 (i.cast (h p.1))) else 0
  change φ (∑w,z (e w))=_
  rw [e.sum_comp z,Fintype.sum_prod_type,map_sum]
  apply Finset.sum_congr rfl;intro x _
  change φ (∑y:Fin n→Bool,if good x=true then f x (fun i=>y (i.cast (h x))) else 0)=_
  by_cases live:good x=true
  · simp only [if_pos live]
    let d:=((finCongr (h x)).symm).arrowCongr (Equiv.refl Bool)
    exact congrArg φ (d.sum_comp (f x))
  · simp only [if_neg live,Finset.sum_const_zero,map_zero]
end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.joint_sum
