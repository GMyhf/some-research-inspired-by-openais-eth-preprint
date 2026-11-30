import Paper7.AlgebraSixPorts
import Paper7.AlgebraRouteBias
import Paper7.AlgebraSixFactors
import Paper7.AlgebraPrintedCopies

/-! The two actual full owner-word layouts on the one permission family,
one six-block restriction, and the two separate inverse-square-root margins. -/

namespace Paper7.TwoLayouts
open Finset MainAverage CopyCuts HeavyWords RouteBias SourceUnions
open scoped Classical BigOperators
variable {N k K u v:ℕ} {A B:Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
variable [Nonempty (Fin K)]

theorem transfer {X Y:Type} [Fintype X] [Fintype Y] (e:X≃Y) (β:Y→ℚ) (c:Y→Bool):
    mean (fun z=>β (e z)*PairBias.centered (fun x=>c (e x)) z)=mean (fun z=>β z*PairBias.centered c z):=by
  have m:mean (PairBias.bit (fun x=>c (e x)))=mean (PairBias.bit c):=MainConditional.mean_equiv e (PairBias.bit c)
  unfold PairBias.centered;rw [m];exact MainConditional.mean_equiv e (fun z=>β z*(PairBias.bit c z-mean (PairBias.bit c)))

structure Choice (fit:6*k≤N) (x:Port N K→Word u A) (y:Port N K→Word v B) (m:Coordinates u v→ℕ) where
  left:Fin (u+1)→Finset A
  right:Fin (v+1)→Finset B
  labels:Equiv.Perm (Fin N)
  copies:Fin k→PairRounding.Option (Fin K)
  margin:∀q,(m q:ℚ)≤|BangCore.dot (AnalysisSplit.vec
    (SixFactors.owner (SixPorts.source fit labels copies) (cut x y left right) false)
    (SixFactors.owner (SixPorts.source fit labels copies) (cut x y left right) true) q)
    (BangCore.bitSign ∘ fun i=>(copies i).2)|

theorem simultaneous (large:8≤N) (fit:6*k≤N) (x:Port N K→Word u A) (y:Port N K→Word v B)
    (main:∀w,Fintype.card A^(u+1)*size x w≤19*Fintype.card (Port N K))
    (appendix:∀w,Fintype.card B^(v+1)*size y w≤38*Fintype.card (Port N K))
    (manyA:22≤Fintype.card A) (manyB:43≤Fintype.card B) (m:Coordinates u v→ℕ)
    (signal:∀q,4*(m q:ℚ)≤k*(3*CommonBias.scale (width q)/1600))
    (noise:∀q,33*Fintype.card (Coordinates u v)*(k:ℚ)≤(m q:ℚ)^2) (positive:∀q,2≤m q):
    Nonempty (Choice fit x y m):=by
  let a:TourSampling.Arrow (Fin N):=⟨fun b=>if b then ⟨1,by omega⟩ else ⟨0,by omega⟩,by intro i j h;cases i <;> cases j <;> simp_all⟩
  let e:=SixPorts.physical (N:=N) (K:=K)
  letI:Nonempty (Port N K):=⟨e (a,Classical.arbitrary (Fin K))⟩
  obtain ⟨U,V,β,bb,cor⟩:=joined x y main appendix manyA manyB
  let C:=cut x y U V
  have real(q:Coordinates u v):4*(m q:ℚ)≤k*|mean (fun z=>β (e z)*PairBias.centered (fun p=>C q (e p)) z)|:=by
    rw [transfer];exact (signal q).trans (mul_le_mul_of_nonneg_left (cor q) (Nat.cast_nonneg _))
  obtain ⟨σ,w,realize⟩:=PairRounding.restriction large fit a (fun p=>β (e p)) (fun p=>bb _) (fun q p=>C q (e p)) m real noise positive
  refine ⟨⟨U,V,σ,w,fun q=>?_⟩⟩
  have h:=realize q
  change (m q:ℚ)≤|∑b,PairRounding.signed (fun p=>C q (SixPorts.physical p)) (SixPorts.arcs fit σ b) (w b)| at h
  rw [SixPorts.signed_actual] at h;exact h

open PhysicalCells HCPermissions DefinitionalCNF CNFCloning OrdinaryPermissions
variable (root:Fin N) (sgn:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
  (left:Position (PhysicalCells.F root sgn)→Word u A×Word u A)
  (right:(Position (PhysicalCells.F root sgn)×Bool)→Word v B×Word v B)

noncomputable def mainWord (p:Port N K):Word u A:=(left (inPos root sgn p)).1
noncomputable def appendixWord (p:Port N K):Word v B:=(right (inWire root sgn p)).1

set_option maxHeartbeats 1200000 in
theorem source (large:8≤N) (fit:6*k≤N)
    (main:∀w z,(Fintype.card A^(u+1))^2*size left (w,z)≤2*lengthSum (PhysicalCells.F root sgn))
    (appendix:∀w z,(Fintype.card B^(v+1))^2*size right (w,z)≤2*Fintype.card (Position (PhysicalCells.F root sgn)×Bool))
    (density:2*lengthSum (PhysicalCells.F root sgn)≤19*Fintype.card (Port N K))
    (manyA:22≤Fintype.card A) (manyB:43≤Fintype.card B) (m:Coordinates u v→ℕ)
    (signal:∀q,4*(m q:ℚ)≤k*(3*CommonBias.scale (width q)/1600))
    (noise:∀q,33*Fintype.card (Coordinates u v)*(k:ℚ)≤(m q:ℚ)^2) (positive:∀q,2≤m q):
    Nonempty (Choice fit (mainWord root sgn left) (appendixWord root sgn right) m):=by
  apply simultaneous large fit _ _ _ _ manyA manyB m signal noise positive
  · intro w
    have card:Fintype.card (Word u A)=Fintype.card A^(u+1):=by rw [Fintype.card_fun,Fintype.card_fin]
    have full(w z:Word u A):(Fintype.card (Word u A))^2*size left (w,z)≤2*lengthSum (PhysicalCells.F root sgn):=by rw [card];exact main w z
    have e:=CellOwnership.marginal (inPos root sgn) left (mainWord root sgn left) (fun _=>rfl) _ full w
    rw [card] at e;exact e.trans density
  · intro w
    have card:Fintype.card (Word v B)=Fintype.card B^(v+1):=by rw [Fintype.card_fun,Fintype.card_fin]
    let M:=Fintype.card (Position (PhysicalCells.F root sgn)×Bool)
    have full(w z:Word v B):(Fintype.card (Word v B))^2*size right (w,z)≤2*M:=by rw [card];exact appendix w z
    have e:=CellOwnership.marginal (inWire root sgn) right (appendixWord root sgn right) (fun _=>rfl) M full w
    have sz:M=lengthSum (PhysicalCells.F root sgn)*2:=by unfold M;rw [Fintype.card_prod,Fintype.card_bool,positions]
    rw [sz,card] at e;exact e.trans (by omega)

#print axioms transfer
#print axioms simultaneous
#print axioms source
end Paper7.TwoLayouts
