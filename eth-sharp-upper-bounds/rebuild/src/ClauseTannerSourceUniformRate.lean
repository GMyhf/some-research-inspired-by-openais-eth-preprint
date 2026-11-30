import ClauseTannerSearchSource
import ClauseTannerTariff

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy

/-- Quantitative no-advice source search conversion. A uniform call
envelope is justified by a literal source-subroutine trace on every live
rank. All aggregate costs refer to the very same ordinary run. -/
theorem actual_source_uniform_rate {α : Type} (a : SearchSource α) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A b C e K h L v : Nat,
      ∀ (s : α) (T W : Nat),
      (∀ j : Fin (a.limit s), ∃ u≤T,
        FileCall.Returns D d (Fields.word (a.state s j.val).request)
          (Fields.word (mask 2 (acceptScore (a.test s) j.val))) u W) →
      let setup := A*((a.src s).length+1)^b
      let states := fun j=>(a.state s j).encode
      let ℓ := 6*a.rw s+4+(a.dataFields s).2.length+4
      let fixed := K*((states 0).length+(states (a.limit s)).length+1)^h
      let retire := L*((a.endBank s).encode.length+1)^v
      let each := C*(ℓ+4)^e
      ∃ u≤setup+1+fixed+a.limit s*(116*(ℓ+1)+28*(each+T))+1+retire,
        FileCall.Returns Z z (Fields.word (a.src s)) (Fields.word (a.finalRank s).out) u
          (max (max setup (max fixed (116*(ℓ+1)+16*(each+W)))) retire) := by
  obtain ⟨Z,z,A,b,C,e,K,h,L,v,base⟩ := actual_search_from_source a D d
  refine ⟨Z,z,A,b,C,e,K,h,L,v,?_⟩
  intro s T W ready setup states ℓ fixed retire each
  classical
  choose t rate run using ready
  let clock (j : Nat) := if H:j<a.limit s then t ⟨j,H⟩ else 0
  have call_ : ∀ j<a.limit s,FileCall.Returns D d (Fields.word (a.state s j).request)
      (Fields.word (mask 2 (acceptScore (a.test s) j))) (clock j) ((fun _=>W) j) := by
    intro j H
    simpa only [clock,dif_pos H] using run ⟨j,H⟩
  obtain ⟨u,hu,done⟩ := base s clock (fun _=>W) call_
  have cost : ∀ j<a.limit s, clock j≤T := by
    intro j H
    simpa only [clock,dif_pos H] using rate ⟨j,H⟩
  have cap := ranked_tariff (a.rw s) 2 (a.limit s) (a.dataFields s).2 (acceptScore (a.test s)) 2
    C e T W clock (fun _=>W) cost (by intro j hj; exact le_rfl)
  refine ⟨u,?_,space_mono done ?_⟩
  · apply hu.trans
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left cap.1 _) 1) _
  · exact max_le_max (max_le_max le_rfl (max_le_max le_rfl cap.2)) le_rfl

#print axioms actual_source_uniform_rate
end SharpETH.GeneralSender.ClauseBank
