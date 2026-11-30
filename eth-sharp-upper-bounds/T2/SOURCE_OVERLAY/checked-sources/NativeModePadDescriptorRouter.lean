import NativeModePadDescriptorCollector

set_option autoImplicit false
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive
open NativeVertexIngress (Packet)

def extendedPacketTable (J P : Nat) (left right : Fin J → Packet)
    (pl pr : Packet) : Fin ((J+P)+(J+P)) → Packet :=
  Fin.addCases (Fin.addCases left (fun _ : Fin P => pl))
    (Fin.addCases right (fun _ : Fin P => pr))

/-- Raw ordinal dispatch, with no supplied side, old-index or routing table. -/
def routedPacketBytes (J P : Nat) (left right : Fin J → Packet)
    (pl pr : Packet) (j : Nat) : List Bool :=
  if h : j<J then (left ⟨j,h⟩).bytes
  else if h1 : j<J+P then pl.bytes
  else if h : j<(J+P)+J then
    (right ⟨j-(J+P),by omega⟩).bytes
  else if j<(J+P)+(J+P) then pr.bytes else []

theorem routed_packet_bytes (J P : Nat) (left right : Fin J → Packet)
    (pl pr : Packet) (j : Nat) :
    routedPacketBytes J P left right pl pr j =
      if h : j<(J+P)+(J+P) then (extendedPacketTable J P left right pl pr ⟨j,h⟩).bytes
      else [] := by
  unfold routedPacketBytes
  by_cases h0 : j<J
  · have h : j<(J+P)+(J+P) := by omega
    rw [dif_pos h0,dif_pos h]
    have eq : Fin.castAdd (J+P) (Fin.castAdd P (⟨j,h0⟩ : Fin J)) =
        (⟨j,h⟩ : Fin ((J+P)+(J+P))) := Fin.ext rfl
    simp only [←eq,extendedPacketTable,Fin.addCases_left]
  · rw [dif_neg h0]
    by_cases h1 : j<J+P
    · have h : j<(J+P)+(J+P) := by omega
      let i : Fin P := ⟨j-J,by omega⟩
      have eq : Fin.castAdd (J+P) (Fin.natAdd J i) =
          (⟨j,h⟩ : Fin ((J+P)+(J+P))) := by
        apply Fin.ext
        change J+(j-J)=j
        omega
      rw [dif_pos h1,dif_pos h]
      simp only [←eq,extendedPacketTable,Fin.addCases_left,Fin.addCases_right]
    · rw [dif_neg h1]
      by_cases h2 : j<(J+P)+J
      · have h : j<(J+P)+(J+P) := by omega
        let i : Fin J := ⟨j-(J+P),by omega⟩
        have eq : Fin.natAdd (J+P) (Fin.castAdd P i) =
            (⟨j,h⟩ : Fin ((J+P)+(J+P))) := by
          apply Fin.ext
          change (J+P)+(j-(J+P))=j
          omega
        rw [dif_pos h2,dif_pos h]
        simp only [←eq,extendedPacketTable,Fin.addCases_left,Fin.addCases_right]
        exact congrArg (fun k : Fin J => (right k).bytes) (Fin.ext rfl)
      · rw [dif_neg h2]
        by_cases h : j<(J+P)+(J+P)
        · let i : Fin P := ⟨j-((J+P)+J),by omega⟩
          have eq : Fin.natAdd (J+P) (Fin.natAdd J i) =
              (⟨j,h⟩ : Fin ((J+P)+(J+P))) := by
            apply Fin.ext
            change (J+P)+(J+(j-((J+P)+J)))=j
            omega
          rw [if_pos h,dif_pos h]
          simp only [←eq,extendedPacketTable,Fin.addCases_right]
        · rw [if_neg h,dif_neg h]

#print axioms routed_packet_bytes
end SharpETH.Compact.NeutralPadding

set_option autoImplicit false
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

private theorem measured_tally_sum {X : Type} (src : X → List Bool)
    (f g : X → Nat)
    (f_ : Prints src (fun x=>tally (f x)))
    (g_ : Prints src (fun x=>tally (g x))) :
    Prints src (fun x=>tally (f x+g x)) := by
  let ns := fun x : X=>![f x,g x]
  have ns_ (i : Fin 2) : Prints src (fun x=>tally (ns x i)) := by
    fin_cases i
    · exact f_
    · exact g_
  exact term src (by decide : 2≤252) ns ns_ ((Term.var 0).plus (Term.var 1))

private theorem measured_desc_cut {X : Type} (src : X → List Bool) (b : X → Nat)
    (B : Prints src (fun x=>tally (b x))) :
    Computes (graphSite src) (fun s=>tally (s.2+1-b s.1)) := by
  let p := copy (graphSite src)
  let j := p.second.successor
  let bound := p.first.then_ (B.reindex Prod.fst)
  apply ((j.both bound).then_
    (difference (fun s : X × Nat=>tally (s.2+1))
      (fun s=>tally (b s.1)))).computes.congr
  intro s
  simp [tally]

/-- Four-way actual measured dispatch for the padded descriptor. The
payload programs consume the same site; in the true right-old arm the
caller uses the original packet producer at index j−P. -/
theorem actual_four_region_descriptor_route {X : Type} (src : X → List Bool)
    (J P : X → Nat)
    (J_ : Prints src (fun x=>tally (J x)))
    (P_ : Prints src (fun x=>tally (P x)))
    (oldL newL oldR newR : X × Nat → List Bool)
    (fL : Computes (graphSite src) oldL) (gL : Computes (graphSite src) newL)
    (fR : Computes (graphSite src) oldR) (gR : Computes (graphSite src) newR) :
    Computes (graphSite src) (fun s=>
        if s.2<J s.1 then oldL s
        else if s.2<J s.1+P s.1 then newL s
        else if s.2<(J s.1+P s.1)+J s.1 then oldR s
        else if s.2<(J s.1+P s.1)+(J s.1+P s.1) then newR s
        else []) := by
  let W := fun a : X => J a+P a
  let W_ : Prints src (fun a=>tally (W a)) := measured_tally_sum src J P J_ P_
  let cap := measured_desc_cut src (fun a=>W a+W a) (measured_tally_sum src W W W_ W_)
  let co := measured_desc_cut src (fun a=>W a+J a) (measured_tally_sum src W J W_ J_)
  let cm := measured_desc_cut src W W_
  let cl := measured_desc_cut src J J_
  let rightNew := SharpUpper.Canonical.Loop.Computes.selectEmpty cap gR
    (constant (graphSite src) []).computes
  let rightAll := SharpUpper.Canonical.Loop.Computes.selectEmpty co fR rightNew
  let leftNew := SharpUpper.Canonical.Loop.Computes.selectEmpty cm gL rightAll
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty cl fL leftNew).congr
  intro s
  have cut (b : Nat) : (tally (s.2+1-b)).length=0 ↔ s.2<b := by
    simp only [tally,List.length_replicate]
    omega
  change (if (tally (s.2+1-J s.1)).length=0 then oldL s
    else if (tally (s.2+1-W s.1)).length=0 then newL s
    else if (tally (s.2+1-(W s.1+J s.1))).length=0 then oldR s
    else if (tally (s.2+1-(W s.1+W s.1))).length=0 then newR s else []) = _
  simp only [cut,W]

#print axioms actual_four_region_descriptor_route
end SharpETH.Compact.NeutralPadding
