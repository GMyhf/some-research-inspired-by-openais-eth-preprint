import OriginalRankTannerNestedSource03
import ClauseTannerTariff

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh

/-- Exact one-run polynomial radius and linear-in-enumerated-points clock
for the inner Tanner verifier, using the width of actual retained frames. -/
theorem actual_local_inner_rate :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ A a C e K h L b M f : Nat,
      ∀ s : LocalInner,
        let inner := s.packed.state
        let sigma := 6*inner.rw+4+inner.body.length+4
        let wait := M*(4*inner.rw+inner.body.length+3)^f
        let start := A*(s.raw.length+1)^a
        let fixed := K*(sigma+sigma+1)^h
        let post := L*(sigma+1)^b
        let setup := C*(sigma+4)^e
        ∃ u ≤ start+1+(fixed+inner.limit*(116*(sigma+1)+28*(setup+wait))+1+post),
          FileCall.Returns D o (Fields.word s.raw)
            (Fields.word [rankedGood s.c s.d s.cutoff s.candidate])
            u (max start (max (max fixed (116*(sigma+1)+16*(setup+wait))) post)) := by
  obtain ⟨D,o,A,a,C,e,K,h,L,b,M,f,run⟩ := entire_local_candidate
  refine ⟨D,o,A,a,C,e,K,h,L,b,M,f,?_⟩
  intro s inner sigma wait start fixed post setup
  let states := fun j=>(render inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2 j).encode
  let tariff := fun j=>M*(((render inner.rw 2 inner.limit inner.body
    (acceptScore inner.bad) 2 j).request).length+1)^f
  have len (j : Nat) : (states j).length = sigma := render_length _ _ _ _ _ _ _
  have constant (j : Nat) : tariff j = wait := by
    unfold tariff wait
    rw [rank_request_length]
  obtain ⟨T,tight,u,hu,trace⟩ := run s
  have wt (j : Nat) (hj : j < inner.limit) : T j ≤ wait :=
    (tight j hj).trans_eq (constant j)
  have ws (j : Nat) (_ : j < inner.limit) : tariff j ≤ wait := (constant j).le
  have bound := ranked_tariff inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2
    C e wait wait T tariff wt ws
  let prep := fun j=>C*((false::states j).length+2+1)^e
  let f0 := K*((states 0).length+(states inner.limit).length+1)^h
  let p0 := L*((states inner.limit).length+1)^b
  change u ≤ start+1+(f0+spent states (fun j=>prep j+T j) inner.limit+1+p0) at hu
  change FileCall.Returns D o (Fields.word s.raw) (Fields.word [rankedGood s.c s.d s.cutoff s.candidate]) u
    (max start (max (max f0 (spaceAt states (fun j=>prep j+tariff j) inner.limit)) p0)) at trace
  dsimp only [f0,p0] at hu trace
  rw [len 0,len inner.limit] at hu trace
  refine ⟨u,?_,space_mono trace ?_⟩
  · apply hu.trans
    exact Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left bound.1 fixed) 1) post) (start+1)
  · exact max_le_max le_rfl (max_le_max (max_le_max le_rfl bound.2) le_rfl)

#print axioms actual_local_inner_rate
/-- Exact one-run polynomial radius and linear-in-enumerated-points clock
for the inner Tanner verifier, using the width of actual retained frames. -/
theorem actual_graph_inner_rate :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ A a C e K h L b M f : Nat,
      ∀ s : GraphInner,
        let inner := s.packed.state
        let sigma := 6*inner.rw+4+inner.body.length+4
        let wait := M*(4*inner.rw+inner.body.length+3)^f
        let start := A*(s.raw.length+1)^a
        let fixed := K*(sigma+sigma+1)^h
        let post := L*(sigma+1)^b
        let setup := C*(sigma+4)^e
        ∃ u ≤ start+1+(fixed+inner.limit*(116*(sigma+1)+28*(setup+wait))+1+post),
          FileCall.Returns D o (Fields.word s.raw)
            (Fields.word [goodStream s.d s.c s.cutoff s.candidate])
            u (max start (max (max fixed (116*(sigma+1)+16*(setup+wait))) post)) := by
  obtain ⟨D,o,A,a,C,e,K,h,L,b,M,f,run⟩ := entire_graph_candidate
  refine ⟨D,o,A,a,C,e,K,h,L,b,M,f,?_⟩
  intro s inner sigma wait start fixed post setup
  let states := fun j=>(render inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2 j).encode
  let tariff := fun j=>M*(((render inner.rw 2 inner.limit inner.body
    (acceptScore inner.bad) 2 j).request).length+1)^f
  have len (j : Nat) : (states j).length = sigma := render_length _ _ _ _ _ _ _
  have constant (j : Nat) : tariff j = wait := by
    unfold tariff wait
    rw [rank_request_length]
  obtain ⟨T,tight,u,hu,trace⟩ := run s
  have wt (j : Nat) (hj : j < inner.limit) : T j ≤ wait :=
    (tight j hj).trans_eq (constant j)
  have ws (j : Nat) (_ : j < inner.limit) : tariff j ≤ wait := (constant j).le
  have bound := ranked_tariff inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2
    C e wait wait T tariff wt ws
  let prep := fun j=>C*((false::states j).length+2+1)^e
  let f0 := K*((states 0).length+(states inner.limit).length+1)^h
  let p0 := L*((states inner.limit).length+1)^b
  change u ≤ start+1+(f0+spent states (fun j=>prep j+T j) inner.limit+1+p0) at hu
  change FileCall.Returns D o (Fields.word s.raw) (Fields.word [goodStream s.d s.c s.cutoff s.candidate]) u
    (max start (max (max f0 (spaceAt states (fun j=>prep j+tariff j) inner.limit)) p0)) at trace
  dsimp only [f0,p0] at hu trace
  rw [len 0,len inner.limit] at hu trace
  refine ⟨u,?_,space_mono trace ?_⟩
  · apply hu.trans
    exact Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left bound.1 fixed) 1) post) (start+1)
  · exact max_le_max le_rfl (max_le_max (max_le_max le_rfl bound.2) le_rfl)

#print axioms actual_graph_inner_rate
end SharpETH.GeneralSender.ClauseBank


