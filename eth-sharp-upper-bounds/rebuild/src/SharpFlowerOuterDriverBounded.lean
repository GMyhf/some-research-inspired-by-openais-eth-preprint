import SharpFlowerMeasuredLeaf
import SharpFlowerOptimalStream

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open ETHSharpOuter.SparseDfs CanonicalStreamExact

def leafBoundLaw (k : ℕ) (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ) : Prop :=
  ∀ x : Legal (k:=k), x.M=ETHSharpOuter.sourceParameter k x.vars →
    (∀ c H, ¬violation x.form x.M c H) → clean x.form →
    ∃ t≤DT x.vars, FileCall.Returns D d (Fields.word (pair x.header x.canonical.vector))
      (Fields.word (mask (x.vars+1) (weight x.form (fun _=>(1:ℕ))))) t (DW x.vars)

private theorem certifiedBounded {k : ℕ} (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ)
    (law : leafBoundLaw k D d DT DW)
    (v : Legal (k:=k)) (m : v.M=ETHSharpOuter.sourceParameter k v.vars)
    {l : LeafEvent} {s y : LogicalState v.vars k}
    (logic : RuntimeNode.Linked v.header (v.vars+1) (fun G=>weight G (fun _=>(1:ℕ))) s y (.inr l))
    (cert : CertifiedEvent v.vars k v.header (fun G=>weight G (fun _=>(1:ℕ))) (.inr l)) :
    ∃ t≤DT v.vars, FileCall.Returns D d (Fields.word l.request)
      (Fields.word (mask l.add.width l.add.leaf)) t (DW v.vars) := by
  obtain ⟨x,eq,terminal,clean_,same,req,val⟩:=cert
  have len (a : Legal (k:=k)) : a.header.length=2*a.vars+a.M+1 := by
    change (Fields.unary (tally a.vars).length++(tally a.vars++tally a.M)).length=_
    rw [List.length_append,List.length_append,ResidueSegments.unary_length]
    simp only [tally,List.length_replicate]
    omega
  have H := congrArg List.length same
  rw [len,len,eq] at H
  have m' : x.M=ETHSharpOuter.sourceParameter k x.vars := by rw [eq,←m];omega
  obtain ⟨t,clock,ret⟩:=law x m' terminal clean_
  refine ⟨t,eq ▸ clock,?_⟩
  have wEq : l.add.width=x.vars+1 :=
    (Linked.leaf_width logic).trans (congrArg (fun n=>n+1) eq.symm)
  have sameWeight (a b : ℕ) (e:a=b) (F : Form (Fin a)) :
      weight (e ▸ F) (fun _=>(1:ℕ))=weight F (fun _=>(1:ℕ)) := by
    cases e;rfl
  have vEq : l.add.leaf=weight x.form (fun _=>(1:ℕ)) :=
    val.trans (sameWeight _ _ eq x.form)
  rw [req,wEq,vEq,←eq]
  exact ret

set_option maxHeartbeats 1500000 in
/-- Exact sparse DFS after the checked raw stack boot. Both H and D
subprograms are fixed before inputs. The occurrence trace is generated
by the verified native selector; each leaf call must be a real D run.
No additional completed-list state or free semantic count is present. -/
theorem native_driver_bounded (k : ℕ) (k₂ : 2≤k)
    (H : Routine) (fee : ℕ→ℕ)
    (hLaw : ∀ a : TotalStream k, ∃ t≤fee (a.input.length+1), ∃ W≤fee (a.input.length+1),
      H.takes a.input a.output t W)
    (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ) (dLaw : leafBoundLaw k D d DT DW) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a C c B b K e : ℕ,
      ∀ (x : BareRaw) (width : widthAtMost (relabelRows x.rows) k),
      let y:=x.root k width
      ∃ walks : ℕ, ∃ states : ℕ→Word, ∃ ev : ℕ→Event,
      ∃ sT sW ℓT ℓW : ℕ→ℕ,
      let price := fun j=>A*((ev j).payload.length+1)^a
      let extra := fun j=>match ev j with
        | .inl g => B*(g.input.length+1)^b
        | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
      let visits := fun j=>sT j+1+price j+extra j+(if (ev j).tag then ℓT j else 0)
      let rooms := fun j=>max (sW j) (price j+extra j+(if (ev j).tag then ℓW j else 0))
      let fixed := K*((states 0).length+(states walks).length+1)^e
      states 0=(x.clean_.boot k).end_ ∧
      walks≤4*(x.fuel k+1)*2^(x.vars/ETHSharpOuter.quota (optimalScale x.vars)) ∧
      (∀ j<walks, sT j≤fee ((states j).length+2) ∧ sW j≤fee ((states j).length+2)) ∧
      (∀ j<walks,ℓT j≤DT x.vars ∧ ℓW j=DW x.vars) ∧
      (∀ j≤walks,(states j).length≤
        2*y.header.length+2*(x.fuel k+2)*(2*(2*x.fuel k+(2*x.vars+1)^k+1)+1)+(x.vars+1)+2) ∧
      (∃ t≤fixed+spent states visits walks, FileCall.Returns Z o (Fields.word (x.clean_.boot k).end_)
        (Fields.word (stateFile y.header [] (mask (x.vars+1) (weight (relabelRows x.rows) (fun _=>(1:ℕ))))))
        t (max fixed (spaceAt states rooms walks))) := by
  classical
  obtain ⟨Z,o,A,a,C,c,B,b,K,e,go⟩:=physical_walk H.device H.out D d
  refine ⟨Z,o,A,a,C,c,B,b,K,e,?_⟩
  intro x wide
  let y:=x.root k wide
  let w:=x.vars+1
  let wt := fun _ : (Fin x.vars→Bool)=>(1:ℕ)
  let cost := fun F : Form (Fin x.vars)=>weight F wt
  obtain ⟨T,tree⟩:=x.root_native_tree k wide
  have yes : clean y.form := x.root_clean k wide
  obtain ⟨n,total,t⟩:=tree.has_measured_search hLaw yes cost w 0 []
  obtain ⟨s,ev,sT,sW,h0,hEnd,linked,cert,bills,times⟩:=t.indexed
  have m : y.M=ETHSharpOuter.sourceParameter k y.vars := rfl
  have branch (j : ℕ) (hj:j<n) :
      ∃ t≤DT x.vars, ∀ l, ev j=.inr l →
          FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) t (DW x.vars) := by
    cases q:ev j with
    | inl g => exact ⟨0,Nat.zero_le _,by simp⟩
    | inr l =>
      have H := linked j hj
      have C := cert j hj
      rw [q] at H C
      obtain ⟨time,price,ret⟩:=certifiedBounded D d DT DW dLaw y m H C
      exact ⟨time,price,fun l' eq=>by cases eq;exact ret⟩
  let ℓT (j : ℕ) := if h:j<n then (branch j h).choose else 0
  let ℓW (_ : ℕ) := DW x.vars
  have Dprice (j : ℕ) (hj:j<n) : ℓT j≤DT x.vars ∧ ℓW j=DW x.vars :=
    ⟨by simpa only [ℓT,dif_pos hj] using (branch j hj).choose_spec.1,rfl⟩
  have query (j : ℕ) (hj:j<n) (l : LeafEvent) (h:ev j=.inr l) :
      FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) (ℓT j) (ℓW j) := by
    simpa only [ℓT,ℓW,dif_pos hj] using (branch j hj).choose_spec.2 l h
  let states:=fun j=>RuntimeNode.file y.header w (s j)
  have initial : states 0=(x.clean_.boot k).end_ := by
    rw [show states 0=RuntimeNode.file y.header w (s 0) from rfl,h0]
    exact (x.root_output_word k wide T).symm
  have start : (s 0).1.isEmpty=false := by rw [h0];rfl
  have stop : (s n).1.isEmpty=true := by rw [hEnd];rfl
  have active {u v : LogicalState x.vars k} {q : Event} (p : RuntimeNode.Linked y.header w cost u v q) : u.1.isEmpty=false := by cases p <;> rfl
  obtain ⟨u,hu,ret⟩:=go n states ev sT sW ℓT ℓW (fun j=>(s j).1.isEmpty) start stop
    (fun j hj=>⟨active (linked j hj),(linked j hj).result,times j hj,query j hj⟩)
  let ghost:=fun j=>((s j).1.map Prod.snd,(s j).2)
  have gh0 : ghost 0=([T],0) := by simp [ghost,h0]
  have ghN : (ghost n).1=[] := by simp [ghost,hEnd]
  have norm : y.form=normalize (relabelRows x.rows) := x.root_form k wide
  have anti : antichain y.form := by rw [norm]; exact minimal_antichain _
  have w₀ : widthAtMost y.form k := by rw [norm]; exact normalized_width wide
  have t₀ : OptimalTree (optimalParameter k (Fintype.card (Fin x.vars))) y.form T := by
    rw [Fintype.card_fin]
    exact tree.optimal
  obtain ⟨_,number,nb⟩:=finished_optimal k k₂ anti yes w₀ t₀ wt ghost n gh0 ghN
    (fun j hj=>(linked j hj).logical)
  have normalize_count :
      weight y.form wt=weight (relabelRows x.rows) wt := by
    rw [norm]
    unfold weight
    exact Finset.sum_congr rfl (fun a _=>by rw [propext (normalize_models _ a)])
  have out : states n = stateFile y.header [] (mask w (weight (relabelRows x.rows) wt)) := by
    have c₀ : (s n).2 =weight (relabelRows x.rows) wt := number.trans normalize_count
    have a : (s n).1=[] := by rw [hEnd]
    simp [states,RuntimeNode.file,a,c₀,RuntimeFrame.stackWord]
  have wb : ∀ j≤n,(states j).length≤
      2*y.header.length+2*(x.fuel k+2)*(2*(2*x.fuel k+(2*x.vars+1)^k+1)+1)+w+2 := by
    have a : LegalFuel (x.fuel k) (((s 0).1.map Prod.fst).map RuntimeFrame.fuel) := by
      rw [h0]
      exact root_fuel _
    exact RuntimeFrame.live_bound (fun j=>(s j).1.map Prod.fst) (x.fuel k) n y.header w
      (fun j=>(s j).2) a (fun j hj=>(linked j hj).fuel)
  refine ⟨n,states,ev,sT,sW,ℓT,ℓW,initial,?_,?_,Dprice,wb,u,hu,?_⟩
  · simpa only [Fintype.card_fin,optimal_parameter_eq,BareRaw.fuel,BareRaw.M] using nb
  · intro j hj
    simpa only [states,List.length_cons,Nat.add_assoc] using bills j hj
  · rw [←initial,←out]
    exact ret

#print axioms native_driver_bounded
end ETHSharpOuter.SparseDfs.Flower

