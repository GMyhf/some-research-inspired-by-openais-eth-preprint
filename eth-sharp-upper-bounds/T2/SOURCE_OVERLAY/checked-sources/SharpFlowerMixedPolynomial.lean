import SharpFlowerLocalPolynomial
import SharpFlowerMixedGap

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open scoped BigOperators

theorem local_tariff_mono (A a K b C c U e : ℕ) :
    ∃ Q E : ℕ, ∀ B≥1, localStepTariff B A a K b C c U e≤Q*B^E := by
  let E := 4+a+b+c+e
  refine ⟨U+(C*2^c)+(K*2^b)+72+(28*A)+64,E,?_⟩
  intro B h
  have positive : 0<B := by omega
  have push {j : ℕ} (hj : j≤E) : B^j≤B^E := Nat.pow_le_pow_right positive hj
  have p1 : B^e≤B^E := push (by dsimp [E];omega)
  have p2 : B^c≤B^E := push (by dsimp [E];omega)
  have p3 : B^b≤B^E := push (by dsimp [E];omega)
  have p4 : B^2≤B^E := push (by dsimp [E];omega)
  have p5 : B^(a+1)≤B^E := push (by dsimp [E];omega)
  have p6 : B≤B^E := by simpa only [pow_one] using push (j:=1) (by dsimp [E];omega)
  calc
    _ = U*B^e+(C*2^c)*B^c+(K*2^b)*B^b+72*B^2+(28*A)*B^(a+1)+64*B := by
         unfold localStepTariff
         rw [mul_pow,mul_pow,pow_succ B a, pow_two B]
         ring
    _ ≤ U*B^E+(C*2^c)*B^E+(K*2^b)*B^E+72*B^E+(28*A)*B^E+64*B^E :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ p1) (Nat.mul_le_mul_left _ p2)) (Nat.mul_le_mul_left _ p3))
        (Nat.mul_le_mul_left _ p4)) (Nat.mul_le_mul_left _ p5)) (Nat.mul_le_mul_left _ p6)
    _ = _ := by ring

theorem actual_first_min_mono (k d : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ p : Entry d,
      let P:=C*(p.input.length+2)^e
      ∃ t≤P, ∃ R≤P, FileCall.Returns Z o (Fields.word p.input) (Fields.word (p.result k)) t R := by
  obtain ⟨Z,o,A,a,K,b,C,c,U,e,run_⟩ := actual_first_min_poly k d
  obtain ⟨P,h,poly⟩ := local_tariff_mono A a K b C c U e
  refine ⟨Z,o,P,h,?_⟩
  intro p
  obtain ⟨t,ht,R,hR,ret⟩ := run_ p
  have bound := poly (p.input.length+2) (by omega)
  exact ⟨t,ht.trans bound,R,hR.trans bound,ret⟩

/-- All gaps have a single clock/radius polynomial. Dispatch computes
the actual gap on the retained physical record, just as the original
mixed-gap implementation; no free per-input program choice. -/
theorem actual_mixed_first_min_poly (k : ℕ) :
    ∃ Z : Routine, ∃ A a B b C c : ℕ,
      ∀ x : Mixed k,
        let P := A*(x.2.input.length+1)^a
        let Q := B*(x.2.input.length+1)^b
        let S := C*(x.2.input.length+2)^c
        ∃ t≤P+1+Q+S, ∃ R≤P+Q+S,
          Z.takes x.2.input (mixedResult k x) t R := by
  classical
  have runs (i : Fin (k+1)) := actual_first_min_mono k i.val
  choose D d C c ok using runs
  let rs (i : Fin (k+1)) : Routine := ⟨D i,d i⟩
  let C₀ := ∑ i, C i
  let c₀ := ∑ i, c i
  obtain ⟨Z,A,a,B,b,dispatch⟩ := computed_gap_dispatch rs
  refine ⟨Z,A,a,B,b,C₀,c₀,?_⟩
  intro x
  let P:=A*(x.2.input.length+1)^a
  let Q:=B*(x.2.input.length+1)^b
  let S:=C₀*(x.2.input.length+2)^c₀
  have Cb : C x.1≤C₀ := by
    exact Finset.single_le_sum (f:=C) (fun _ _=>Nat.zero_le _) (Finset.mem_univ x.1)
  have cb : c x.1≤c₀ := by
    exact Finset.single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) (Finset.mem_univ x.1)
  have bound : C x.1*(x.2.input.length+2)^c x.1≤S := by
    exact Nat.mul_le_mul Cb (Nat.pow_le_pow_right (by omega) cb)
  obtain ⟨t,ht,R,hR,ret⟩ := ok x.1 x.2
  obtain ⟨u,hu,out⟩ := dispatch x t R ret
  have h₁ := ht.trans bound
  have h₂ := hR.trans bound
  refine ⟨u,?_,max P (Q+R),?_,out⟩
  · change u≤P+1+Q+t at hu
    change u≤P+1+Q+S
    omega
  · change max P (Q+R)≤P+Q+S
    exact max_le (by omega) (by omega)

#print axioms actual_first_min_mono
#print axioms actual_mixed_first_min_poly
end ETHSharpOuter.SparseDfs.Flower

