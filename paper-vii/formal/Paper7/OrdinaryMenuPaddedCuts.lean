import Paper7.OrdinaryMenuPaddedBias
import Paper7.AlgebraPermissionReceiverHosts
import Paper7.AlgebraTwoPrinted
/-! The padded MAIN and selected D words share exactly the positive
permission population. Their density constants can differ, and the
same signed six-block restriction prices mixed receivers on this cube. -/
namespace Paper7.OrdinaryMenuCore
open Finset MainAverage WordMoments SourceUnions HeavyWords RouteBias TwoLayouts CopyCuts
open scoped Classical BigOperators
section
variable {E A B:Type} [Fintype E] [Nonempty E] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] {u v:ℕ}
theorem joined_ (x:E→Word u A) (y:E→Word v B) (CM CD:ℕ)
    (main:∀w,Fintype.card A^(u+1)*size x w≤CM*Fintype.card E)
    (appendix:∀w,Fintype.card B^(v+1)*size y w≤CD*Fintype.card E)
    (left:10*CM≤9*Fintype.card A) (right:10*CD≤9*Fintype.card B):
    ∃U:Fin (u+1)→Finset A,∃V:Fin (v+1)→Finset B,∃β:E→ℚ,(∀p,|β p|≤1) ∧ ∀q,
      3*CommonBias.scale (max CM CD*width q)/1600≤|mean (fun e=>β e*PairBias.centered (cut x y U V q) e)|:=by
  obtain ⟨U,bu⟩:=groups x CM main left
  obtain ⟨V,bv⟩:=groups y CD appendix right
  let L(i:Fin (u+1))(a:A):=decide (a∈U i)
  let R(j:Fin (v+1))(b:B):=decide (b∈V j)
  obtain ⟨β,bb,l,r⟩:=OrdinaryMenuCore.simultaneous (max CM CD) x y L R
    (fun w=>by simp only [Fintype.card_fun,Fintype.card_fin];exact (main w).trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..)))
    (fun w=>by simp only [Fintype.card_fun,Fintype.card_fin];exact (appendix w).trans (Nat.mul_le_mul_right _ (Nat.le_max_right ..)))
    (fun i=>(bu i).1) (fun i=>(bu i).2) (fun j=>(bv j).1) (fun j=>(bv j).2)
  refine ⟨U,V,β,bb,fun q=>?_⟩
  cases q with
  | inl i=>simpa only [Fintype.card_fin] using l i
  | inr j=>simpa only [Fintype.card_fin] using r j

end
variable {N k K u v:ℕ} {A B:Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
variable [Nonempty (Fin K)]
theorem source_bias {CM CD:ℕ} (large:8≤N) (fit:6*k≤N) (x:Port N K→Word u A) (y:Port N K→Word v B)
    (main:∀w,Fintype.card A^(u+1)*size x w≤CM*Fintype.card (Port N K))
    (appendix:∀w,Fintype.card B^(v+1)*size y w≤CD*Fintype.card (Port N K))
    (manyA:10*CM≤9*Fintype.card A) (manyB:10*CD≤9*Fintype.card B) (m:Coordinates u v→ℕ)
    (signal:∀q,4*(m q:ℚ)≤k*(3*CommonBias.scale (max CM CD*width q)/1600))
    (noise:∀q,33*Fintype.card (Coordinates u v)*(k:ℚ)≤(m q:ℚ)^2) (positive:∀q,2≤m q):
    Nonempty (Choice fit x y m):=by
  let a:TourSampling.Arrow (Fin N):=⟨fun b=>if b then ⟨1,by omega⟩ else ⟨0,by omega⟩,by intro i j h;cases i <;> cases j <;> simp_all⟩
  let e:=SixPorts.physical (N:=N) (K:=K)
  letI:Nonempty (Port N K):=⟨e (a,Classical.arbitrary (Fin K))⟩
  obtain ⟨U,V,β,bb,cor⟩:=joined_ x y CM CD main appendix manyA manyB
  let C:=cut x y U V
  have real(q:Coordinates u v):4*(m q:ℚ)≤k*|mean (fun z=>β (e z)*PairBias.centered (fun p=>C q (e p)) z)|:=by
    rw [transfer];exact (signal q).trans (mul_le_mul_of_nonneg_left (cor q) (Nat.cast_nonneg _))
  obtain ⟨σ,w,realize⟩:=PairRounding.restriction large fit a (fun p=>β (e p)) (fun p=>bb _) (fun q p=>C q (e p)) m real noise positive
  refine ⟨⟨U,V,σ,w,fun q=>?_⟩⟩
  have h:=realize q
  change (m q:ℚ)≤|∑b,PairRounding.signed (fun p=>C q (SixPorts.physical p)) (SixPorts.arcs fit σ b) (w b)| at h
  rw [SixPorts.signed_actual] at h;exact h

end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.source_bias
