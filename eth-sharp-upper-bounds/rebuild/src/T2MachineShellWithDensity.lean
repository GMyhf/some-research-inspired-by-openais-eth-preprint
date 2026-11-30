import T2ClauseCap
import SharpFlowerFixedCountKernel
import T2CountTrim

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Fixed SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization
open SharpETH.Fixed.ConcreteNative
open ETHSharpOuter.SparseDfs.Flower

/-- One selected exact-count machine from the actual canonical bytes. The
remaining live-leaf machine is an explicit premise. In particular this
wrapper does not assume the desired sharp dense time or hide an oracle. -/
theorem t2_machine_shell_with_density (k : Nat) (hk : 2 ≤ k) (D : Decider)
    (oD : Fin D.k) (DT DW : Nat → Nat) (law : LeafRenderer.senderLeafLaw k D oD DT DW) :
    ∃ Z : Routine, ∃ H h G g B b C e K : Nat, ∃ P : ResourcePoly,
      ∀ (i : CanonicalDispatch.Input) (_canon : physicallyCanonical i.rows) (wide : widthOK k i)
          (density : ℝ) (_nonneg : 0 ≤ density)
          (_fit : totalSparse i.n i.rows.length = true →
            easyRows i.rows = false → (i.F.card : ℝ) ≤ density * i.n),
        let L := (src i).length+1
        let W₁ := C*(size i)^e
        let V := B*(L+(CanonicalIngress.sourceCount (CanonicalIngress.asSourceDomain k i wide)).length)^b
        let W₂ := V + (P.eval L + 28*DW i.n)
        let E₂ := V + (P.eval L +
          walkCap k (CanonicalIngress.bare (i.n,i.rows))*(P.eval L+28*DT i.n))
        ∃ t u : Nat, (if totalSparse i.n i.rows.length then
          ((t:ℝ) ≤ (W₁:ℝ)*(2:ℝ)^(exponent k K i density))
          else t ≤ E₂) ∧
          u ≤ H*L^h+1+G*L^g+t ∧
          Z.takes (src i) (out i) u (max (H*L^h) (G*L^g+(if totalSparse i.n i.rows.length then W₁ else W₂))) := by
  obtain ⟨F,f,C,e,K,clause⟩ := sharp_fixed_density k
  obtain ⟨M,m,P,dense⟩ := CanonicalIngress.sharp_outer_source k hk D oD DT DW law
  let s : CanonicalIngress.SourceDomain k → Word := CanonicalIngress.sourceInput
  let u : CanonicalIngress.SourceDomain k → Word := CanonicalIngress.sourceCount
  obtain ⟨N,l,B,b,trim⟩ := trim_dense_output s u M m
  obtain ⟨Z,H,h,G,g,run⟩ := canonical_total_selected_run ⟨F,f⟩ ⟨N,l⟩
  refine ⟨Z,H,h,G,g,B,b,C,e,K,P,?_⟩
  intro i canon wide density nonneg fit
  dsimp only
  let L := (src i).length+1
  let z := CanonicalIngress.asSourceDomain k i wide
  let V := B*(L+(u z).length)^b
  have bytes : s z = src i := rfl
  have cnt : SharpETH.Output.countWord (SharpETH.Output.value (u z)) = out i := by
    rw [show u z = CanonicalIngress.sourceCount z from rfl, CanonicalIngress.fixed_mask_value]
    rfl
  cases hs : totalSparse i.n i.rows.length with
  | true =>
    obtain ⟨t,ht,ok⟩ := clause i canon wide density nonneg (fit hs)
    have chosen : (if totalSparse i.n i.rows.length then (⟨F,f⟩ : Routine) else ⟨N,l⟩).takes
        (src i) (out i) t (C*(size i)^e) := by
      simpa only [hs,if_true] using ok
    obtain ⟨q,hq,last⟩ := run i (out i) t _ chosen
    exact ⟨t,q,by simpa only [hs,if_true] using ht,hq,by simpa only [hs,if_true] using last⟩
  | false =>
    obtain ⟨t,ht,ok⟩ := dense z
    obtain ⟨v,hv,done_⟩ := trim z t _ ok
    have he : v ≤ V+t := by
      change v ≤ B*((s z).length+(u z).length+1)^b+t at hv
      rw [bytes] at hv
      simpa only [V,L,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv
    have done : (⟨N,l⟩ : Routine).takes (src i) (out i) v
        (V+(P.eval L+28*DW i.n)) := by
      unfold Routine.takes
      simpa only [s,u,CanonicalIngress.sourceInput,z,bytes,cnt,V,L,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using done_
    have chosen : (if totalSparse i.n i.rows.length then (⟨F,f⟩ : Routine) else ⟨N,l⟩).takes
        (src i) (out i) v (V+(P.eval L+28*DW i.n)) := by
      simpa only [hs,if_false] using done
    obtain ⟨q,hq,last⟩ := run i (out i) v _ chosen
    have fee : v ≤ V+(P.eval L+walkCap k (CanonicalIngress.bare (i.n,i.rows))*(P.eval L+28*DT i.n)) :=
      he.trans (Nat.add_le_add_left ht _)
    exact ⟨v,q,by simpa only [hs,if_false] using fee,hq,by simpa only [hs,if_false] using last⟩

#print axioms t2_machine_shell_with_density
end SharpETH.Ordinary





