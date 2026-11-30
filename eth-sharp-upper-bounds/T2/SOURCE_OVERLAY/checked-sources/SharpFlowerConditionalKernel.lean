import SharpFlowerNativeRoot
import SharpFlowerRuntimeBudget
import SharpFlowerSearchResource
import SharpFlowerBootResource
import SharpFlowerMeasuredLeaf
import SharpFlowerOptimalStream
import SharpFlowerOuterDriverBounded
import SharpFlowerTannerDispatch


set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open ETHSharpOuter.SparseDfs CanonicalStreamExact

local notation "ℂ[" n "]" => ResourcePoly.constant n
local infixl:65 " +ₚ " => ResourcePoly.plus
local infixl:70 " *ₚ " => ResourcePoly.times
local infixr:80 " ^ₚ " => ResourcePoly.power

private theorem pair_len_0 (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

/-- A polynomial in the *raw model input length*, with k fixed, that
bounds the runtime stack, including all unary counters, bitmap payloads,
reserved second-child continuation and n+1-bit sum. -/
def stackPolynomial (k : ℕ) : ResourcePoly :=
  let S:=ResourcePoly.len
  let A:=(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2)
  let D:=4*k*(3*A)^k
  let Q:=ℂ[5] *ₚ S +ₚ ℂ[2*A] *ₚ (S ^ₚ 2) +ₚ ℂ[2*D] *ₚ (S ^ₚ (2*k+1)) +ₚ ℂ[5]
  let H:=ℂ[2] *ₚ S +ₚ Q +ₚ ℂ[1]
  let F:=ℂ[2] *ₚ Q +ₚ ((ℂ[2] *ₚ S +ₚ ℂ[1]) ^ₚ k) +ₚ ℂ[1]
  ℂ[2] *ₚ H +ₚ ((ℂ[2] *ₚ (Q+ₚℂ[2])) *ₚ (ℂ[2] *ₚ F+ₚℂ[1])) +ₚ S +ₚ ℂ[2]

theorem stack_bound_raw (k : ℕ) (x : BareRaw) (wide : widthAtMost (relabelRows x.rows) k) :
    let y:=x.root k wide
    2*y.header.length+2*(x.fuel k+2)*(2*(2*x.fuel k+(2*x.vars+1)^k+1)+1)+(x.vars+1)+2
      ≤(stackPolynomial k).eval (x.input.length+1) := by
  intro y
  let S:=x.input.length+1
  let A:=(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2)
  let D:=4*k*(3*A)^k
  let Q:=5*S+2*A*S^2+2*D*S^(2*k+1)+5
  have q : (x.boot k).input.length+1≤Q := x.schedule_frame_bound k
  have fy : x.fuel k≤Q := by
    simp only [BareRaw.boot,RawBoot.input,RawBoot.header,pair_len_0,tally,List.length_replicate] at q
    omega
  have m : x.M k≤Q := by
    simp only [BareRaw.boot,RawBoot.input,RawBoot.header,pair_len_0,tally,List.length_replicate] at q
    omega
  have n : x.vars+1≤S := by
    unfold S BareRaw.input
    simp only [pair_len_0,tally,List.length_replicate]
    omega
  have e : y.header.length ≤2*S+Q+1 := by
    change (pair (tally x.vars) (tally (x.M k))).length ≤ _
    simp only [pair_len_0,tally,List.length_replicate]
    omega
  have p : (2*x.vars+1)^k≤(2*S+1)^k := Nat.pow_le_pow_left (by omega) _
  have head := Nat.mul_le_mul_left 2 e
  have frame : 2*(2*x.fuel k+(2*x.vars+1)^k+1)+1≤2*(2*Q+(2*S+1)^k+1)+1 := by omega
  have stackp := Nat.mul_le_mul (show 2*(x.fuel k+2)≤2*(Q+2) by omega) frame
  change _≤2*(2*S+Q+1)+(2*(Q+2))*(2*(2*Q+(2*S+1)^k+1)+1)+S+2
  omega

def stagePolynomial (P : ResourcePoly) (A a C c B b : ℕ) (L : ResourcePoly) : ResourcePoly :=
  let event:=ℂ[4] *ₚ (ℂ[2] *ₚ L +ₚ ℂ[1])
  ResourcePoly.comp (L +ₚ ℂ[2]) P +ₚ ℂ[1] +ₚ (ℂ[A] *ₚ (event ^ₚ a)) +ₚ
    (ℂ[C] *ₚ (event ^ₚ c)) +ₚ (ℂ[B] *ₚ (event ^ₚ b))

def controllerPolynomial (L Q : ResourcePoly) : ResourcePoly :=
  ℂ[72] *ₚ (L +ₚ ℂ[1]) +ₚ (ℂ[28] *ₚ Q) +ₚ ℂ[64]

theorem staged_bound (P : ResourcePoly) (A a C c B b : ℕ) (L : ResourcePoly)
    (states : ℕ→Word) (ev : ℕ→Event) (sT sW ℓT ℓW : ℕ→ℕ)
    (walks S DT DW : ℕ)
    (fit : ∀ j≤walks, (states j).length≤L.eval S)
    (search : ∀ j<walks,sT j≤P.eval ((states j).length+2) ∧ sW j≤P.eval ((states j).length+2))
    (D : ∀ j<walks,ℓT j≤DT ∧ ℓW j≤DW)
    (fields : ∀ j<walks,
      let Y:=4*((states j).length+(states (j+1)).length+1)
      (ev j).payload.length+1≤Y ∧ (match ev j with
      | .inl g=>g.input.length+1
      | .inr l=>l.input.length+(mask l.add.width l.add.leaf).length+1)≤Y) :
    let price := fun j=>A*((ev j).payload.length+1)^a
    let extra := fun j=>match ev j with
      | .inl g => B*(g.input.length+1)^b
      | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
    let visits := fun j=>sT j+1+price j+extra j+(if (ev j).tag then ℓT j else 0)
    let rooms := fun j=>max (sW j) (price j+extra j+(if (ev j).tag then ℓW j else 0))
    let Q:=stagePolynomial P A a C c B b L
    spent states visits walks≤walks*((controllerPolynomial L Q).eval S+28*DT) ∧
      spaceAt states rooms walks≤(controllerPolynomial L Q).eval S+28*DW := by
  intro price extra visits rooms Q
  let E := 4*(2*L.eval S+1)
  have cap (j : ℕ) (hj:j<walks) : visits j≤Q.eval S+DT ∧ rooms j≤Q.eval S+DW := by
    have old := fit j (by omega)
    have next := fit (j+1) (by omega)
    have e := fields j hj
    have major : 4*((states j).length+(states (j+1)).length+1)≤E := by unfold E;omega
    have p := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (e.1.trans major) a)
    have extra_le : extra j≤C*E^c+B*E^b := by
      cases h:ev j with
      | inl a_ =>
        rw [h] at e
        simp only [extra,h]
        exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (e.2.trans major) b)).trans (Nat.le_add_left _ _)
      | inr a_ =>
        rw [h] at e
        simp only [extra,h]
        exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (e.2.trans major) c)).trans (Nat.le_add_right _ _)
    have hT := (search j hj).1.trans (P.mono (show (states j).length+2≤L.eval S+2 by omega))
    have hW := (search j hj).2.trans (P.mono (show (states j).length+2≤L.eval S+2 by omega))
    have dT : (if (ev j).tag then ℓT j else 0)≤DT := by split <;> first|exact (D j hj).1|omega
    have dW : (if (ev j).tag then ℓW j else 0)≤DW := by split <;> first|exact (D j hj).2|omega
    have eq : Q.eval S=P.eval (L.eval S+2)+1+A*E^a+C*E^c+B*E^b := by
      simp only [Q,stagePolynomial,ResourcePoly.eval,ResourcePoly.eval_comp,E]
    rw [eq]
    refine ⟨?_,?_⟩
    · change sT j+1+price j+extra j+(if (ev j).tag then ℓT j else 0)≤_
      change price j≤A*E^a at p
      omega
    · change max (sW j) (price j+extra j+(if (ev j).tag then ℓW j else 0))≤_
      change price j≤A*E^a at p
      exact max_le (by omega) (by omega)
  have both := controller_tariff_separate states visits rooms walks (L.eval S)
    (Q.eval S+DT) (Q.eval S+DW) fit (fun j h=>(cap j h).1) (fun j h=>(cap j h).2)
  have eq (D : ℕ) : 72*(L.eval S+1)+28*(Q.eval S+D)+64 =
      (controllerPolynomial L Q).eval S+28*D := by simp only [controllerPolynomial,ResourcePoly.eval];ring
  simpa only [eq] using both

#print axioms stack_bound_raw
#print axioms staged_bound
end ETHSharpOuter.SparseDfs.Flower



end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open ETHSharpOuter.SparseDfs CanonicalStreamExact

def bufferedInputLen : Event→ℕ
  | .inl g => g.input.length+1
  | .inr l => l.input.length+(mask l.add.width l.add.leaf).length+1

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
theorem driver_with_buffers (k : ℕ) (k₂ : 2≤k)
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
      (∀ j<walks,
        let Y:=4*((states j).length+(states (j+1)).length+1)
        (ev j).payload.length+1≤Y ∧ bufferedInputLen (ev j)≤Y) ∧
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
  refine ⟨n,states,ev,sT,sW,ℓT,ℓW,initial,?_,?_,Dprice,?_,wb,u,hu,?_⟩
  · simpa only [Fintype.card_fin,optimal_parameter_eq,BareRaw.fuel,BareRaw.M] using nb
  · intro j hj
    simpa only [states,List.length_cons,Nat.add_assoc] using bills j hj
  · intro j hj
    have transfer {q : Event} {s next : LogicalState x.vars k}
        (r : RuntimeNode.Linked y.header w cost s next q) :
        let Y:=4*((RuntimeNode.file y.header w s).length+(RuntimeNode.file y.header w next).length+1)
        q.payload.length+1≤Y ∧ bufferedInputLen q≤Y := by
      cases q <;> exact r.local_footprint
    exact transfer (linked j hj)
  · rw [←initial,←out]
    exact ret

#print axioms driver_with_buffers
end ETHSharpOuter.SparseDfs.Flower




end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open CanonicalStreamExact

local notation "ℂ[" n "]" => ResourcePoly.constant n
local infixl:65 " +ₚ " => ResourcePoly.plus
local infixl:70 " *ₚ " => ResourcePoly.times
local infixr:80 " ^ₚ " => ResourcePoly.power

private theorem pair_len_2 (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

def BitmapLeafBound (k : ℕ) : ResourcePoly :=
  let S:=ResourcePoly.len
  let A:=(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2)
  ℂ[4]*ₚ S+ₚ (ℂ[2*A]*ₚ (S^ₚ2)) +ₚ (ℂ[2]*ₚ S+ₚ ℂ[1])^ₚ k +ₚ ℂ[4]

theorem bitmap_leaf_bound {k : ℕ} (x : Legal (k:=k)) (h : x.M=ETHSharpOuter.sourceParameter k x.vars) :
    x.leafDecode.input.length+1≤(BitmapLeafBound k).eval (x.vars+1) := by
  let S:=x.vars+1
  let A:=(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2)
  have cap : ETHSharpOuter.sourceScale x.vars≤x.vars := by
    unfold ETHSharpOuter.sourceScale
    exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.lt_two_pow_self (n:=x.vars)).le
  have M : x.M≤A*S^2 := h ▸ (ETHSharpOuter.source_parameter_bound k x.vars).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) _))
  have bits : x.canonical.vector.length≤(2*S+1)^k :=
    x.canonical.len.trans_le (show (2*x.vars+1)^k≤(2*S+1)^k from Nat.pow_le_pow_left (by unfold S;omega) _)
  change (pair (pair (tally x.vars) (tally x.M)) x.canonical.vector).length+1≤_
  simp only [pair_len_2,tally,List.length_replicate]
  change _≤4*S+2*A*S^2+(2*S+1)^k+4
  rw [Nat.mul_assoc 2 A]
  omega

def senderLeafLaw (k : ℕ) (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ) : Prop :=
  ∀ x : Legal (k:=k), x.M=ETHSharpOuter.sourceParameter k x.vars →
    (∀ c H, ¬violation x.form x.M c H) → clean x.form →
    let leaf:=normalized x.leafDecode
    liveTag leaf=true → ∃ t≤DT x.vars,
      FileCall.Returns D d (Fields.word (tannerSource leaf)) (Fields.word (answer leaf)) t (DW x.vars)

/-- Compose into exactly the resource-aware callback required by the
outer sparse machine. The only subexponential cost is the actual
canonical-source solver's cost. Direct solved branches never call D. -/
theorem physical_leaf_of_canonical {k : ℕ} (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ)
    (h : senderLeafLaw k D d DT DW) :
    ∃ X : Decider, ∃ o : Fin X.k, ∃ Q : ResourcePoly,
      leafBoundLaw k X o (fun n=>Q.eval (n+1)+DT n) (fun n=>Q.eval (n+1)+DW n) := by
  obtain ⟨X,o,R,A,a,B,b,C,c,run_⟩:=leaf_callback k D d
  let U := BitmapLeafBound k
  let L := ℂ[260]*ₚ ((ℂ[256]*ₚ (U^ₚ2))^ₚ3)
  let Q := ResourcePoly.comp U R +ₚ ℂ[2] +ₚ (ℂ[A]*ₚ (L^ₚa)) +ₚ
    (ℂ[B]*ₚ (L^ₚb)) +ₚ (ℂ[C]*ₚ (L^ₚc))
  refine ⟨X,o,Q,?_⟩
  intro x m terminal clean_
  let S:=x.vars+1
  let leaf := normalized x.leafDecode
  have in_ := bitmap_leaf_bound x m
  have mid : (rendered leaf).length+1≤L.eval S := by
    have r := rendered_len leaf
    have q := normalized_len x.leafDecode
    have p := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left in_ 2)
    exact r.trans (Nat.mul_le_mul_left 260 (Nat.pow_le_pow_left (q.trans p) 3))
  have r₀ : R.eval (x.leafDecode.input.length+1)≤R.eval (U.eval S) := R.mono in_
  have pa : A*((rendered leaf).length+1)^a≤A*(L.eval S)^a := Nat.mul_le_mul_left A (Nat.pow_le_pow_left mid a)
  have pb : B*((rendered leaf).length+1)^b≤B*(L.eval S)^b := Nat.mul_le_mul_left B (Nat.pow_le_pow_left mid b)
  have pc : C*((rendered leaf).length+1)^c≤C*(L.eval S)^c := Nat.mul_le_mul_left C (Nat.pow_le_pow_left mid c)
  classical
  have live : ∃ s≤DT x.vars, liveTag leaf=true→
      FileCall.Returns D d (Fields.word (tannerSource leaf)) (Fields.word (answer leaf)) s (DW x.vars) := by
    by_cases positive : liveTag leaf=true
    · obtain ⟨s,b,ret⟩ := h x m terminal clean_ positive
      exact ⟨s,b,fun _=>ret⟩
    · exact ⟨0,Nat.zero_le _,fun p=>False.elim (positive p)⟩
  obtain ⟨s,hs,req⟩:=live
  obtain ⟨t,ht,ret⟩:=run_ x s (DW x.vars) req
  have eqQ : Q.eval S=R.eval (U.eval S)+2+A*(L.eval S)^a+B*(L.eval S)^b+C*(L.eval S)^c := by
    simp only [Q,ResourcePoly.eval,ResourcePoly.eval_comp]
  have withTag (r K : ℕ) (cap:r≤K) :
      (if liveTag leaf then r else B*((rendered leaf).length+1)^b)≤B*(L.eval S)^b+K := by
    by_cases hq:liveTag leaf=true
    · rw [if_pos hq]
      exact cap.trans (Nat.le_add_left _ _)
    · rw [if_neg hq]
      exact pb.trans (Nat.le_add_right _ _)
  refine ⟨t,?_,?_⟩
  · change t≤R.eval (x.leafDecode.input.length+1)+1+
      (A*((rendered leaf).length+1)^a+1+C*((rendered leaf).length+1)^c)+
      (if liveTag leaf then s else B*((rendered leaf).length+1)^b) at ht
    change t≤Q.eval S+DT x.vars
    rw [eqQ]
    calc
      _ ≤ _ := ht
      _ ≤ (R.eval (U.eval S)+1+(A*(L.eval S)^a+1+C*(L.eval S)^c))+
          (B*(L.eval S)^b+DT x.vars) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right r₀ 1)
          (Nat.add_le_add (Nat.add_le_add_right pa 1) pc)) (withTag s _ hs)
      _ = _ := by ring
  · apply space_mono ret
    change max (R.eval (x.leafDecode.input.length+1))
      (max (A*((rendered leaf).length+1)^a)
        (C*((rendered leaf).length+1)^c+
          (if liveTag leaf then DW x.vars else B*((rendered leaf).length+1)^b)))≤_
    change _≤Q.eval S+DW x.vars
    rw [eqQ]
    refine max_le (r₀.trans (by omega)) (max_le (pa.trans (by omega)) ?_)
    exact (Nat.add_le_add pc (withTag _ _ le_rfl)).trans (by omega)

#print axioms bitmap_leaf_bound
#print axioms physical_leaf_of_canonical
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer



end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open ETHSharpOuter.SparseDfs CanonicalStreamExact

local notation "ℂ[" n "]" => ResourcePoly.constant n
local infixl:65 " +ₚ " => ResourcePoly.plus
local infixl:70 " *ₚ " => ResourcePoly.times
local infixr:80 " ^ₚ " => ResourcePoly.power

private theorem pair_len_3 (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

abbrev BoundedRaw (k : ℕ) := {x : BareRaw // widthAtMost (relabelRows x.rows) k}
def exactCount (x : BareRaw) : Word :=
  mask (x.vars+1) (weight (relabelRows x.rows) (fun _=>(1:ℕ)))

def walkCap (k : ℕ) (x : BareRaw) : ℕ :=
  4*(x.fuel k+1)*2^(x.vars/ETHSharpOuter.quota (optimalScale x.vars))

set_option maxHeartbeats 2000000 in
/-- General-density outer scheduler from raw normalized-mask row files,
with exact cutoff and bit count. The actual native search, DFS, prep and
finish stages are installed; the true source solver D is still an explicit
bounded machine premise. Space does not contain the number of visits or DT. -/
theorem sharp_outer_from_real_leaf (k : ℕ) (k₂ : 2≤k)
    (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ)
    (law : leafBoundLaw k D d DT DW) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ P : ResourcePoly,
      ∀ x : BoundedRaw k,
        let S:=x.val.input.length+1
        ∃ t≤P.eval S+(walkCap k x.val)*(P.eval S+28*DT x.val.vars),
          FileCall.Returns M o (Fields.word x.val.input) (Fields.word (exactCount x.val))
            t (P.eval S+28*DW x.val.vars) := by
  obtain ⟨search⟩:=TotalStream.total_search_poly k
  obtain ⟨boot⟩:=BareRaw.exists_full_poly k
  obtain ⟨Z,z,A,a,C,c,B,b,K,e,walk⟩:=driver_with_buffers k k₂ search.program search.cap.eval
    search.runs D d DT DW law
  let L:=stackPolynomial k
  let fixedP:=ℂ[K] *ₚ ((ℂ[2]*ₚ L +ₚ ℂ[1]) ^ₚ e)
  let stageP:=controllerPolynomial L (stagePolynomial search.cap A a C c B b L)
  let tail (x : BoundedRaw k) : Word :=
    stateFile (x.val.root k x.prop).header [] (exactCount x.val)
  have print : Prints tail (fun x=>exactCount x.val) := by
    have p : Prints tail (fun x=>pair [] (exactCount x.val)) :=
      snd_ (fun x : BoundedRaw k=>(x.val.root k x.prop).header) _
    exact p.second
  obtain ⟨T,tout,F,f,finished⟩:=print.returns
  let printP:=ℂ[F] *ₚ ((L +ₚ ℂ[1]) ^ₚ f)
  let P:=boot.cap +ₚ fixedP +ₚ printP +ₚ stageP +ₚ ℂ[2]
  let V := call boot.program.device boot.program.out Z
  let v := slot boot.program.out z
  refine ⟨call V v T,slot v tout,P,?_⟩
  intro x
  let S:=x.val.input.length+1
  obtain ⟨walks,states,ev,sT,sW,ℓT,ℓW,init,number,searchFee,leafFee,packet,stack_bound,
    u,clock,actual⟩:=walk x.val x.prop
  have fit (j : ℕ) (hj:j≤walks) : (states j).length≤L.eval S :=
    (stack_bound j hj).trans (stack_bound_raw k x.val x.prop)
  have stage := staged_bound search.cap A a C c B b L states ev sT sW ℓT ℓW walks S
    (DT x.val.vars) (DW x.val.vars) fit searchFee
    (fun j hj=>⟨(leafFee j hj).1,le_of_eq (leafFee j hj).2⟩) packet
  have hFix : K*((states 0).length+(states walks).length+1)^e≤fixedP.eval S := by
    have old := fit 0 (Nat.zero_le _)
    have new := fit walks le_rfl
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change _≤2*L.eval S+1;omega) _)
  have finLen : (tail x).length≤L.eval S := by
    have q := stack_bound_raw k x.val x.prop
    simp only [tail,stateFile,exactCount,pair_len_3,List.length_nil,size]
    simp only [Nat.mul_zero,Nat.zero_add]
    exact (by omega : _≤
      2*(x.val.root k x.prop).header.length+2*(x.val.fuel k+2)*
      (2*(2*x.val.fuel k+(2*x.val.vars+1)^k+1)+1)+(x.val.vars+1)+2).trans q
  obtain ⟨t,ht,R,hR,begun⟩:=boot.runs x.val
  obtain ⟨q,hq,done_⟩:=finished x
  have pq : q≤printP.eval S := hq.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right finLen 1) _))
  obtain ⟨m,hm,middle⟩:=FileCall.executed boot.program.device boot.program.out Z z
    (Fields.word x.val.input) (Fields.word (x.val.clean_.boot k).end_) (Fields.word (tail x)) t u R _ begun actual
  obtain ⟨j,hj,out⟩:=FileCall.executed V v T tout _ _ _ m q _ q middle done_
  have Tbound : u≤fixedP.eval S+walks*(stageP.eval S+28*DT x.val.vars) := by
    exact clock.trans (Nat.add_le_add hFix stage.1)
  have c : (walks : ℕ)≤walkCap k x.val := number
  have p₀ : boot.cap.eval S+fixedP.eval S+printP.eval S+2≤P.eval S := by
    change _≤boot.cap.eval S+fixedP.eval S+printP.eval S+stageP.eval S+2
    omega
  have p₁ : stageP.eval S≤P.eval S := by
    change _≤boot.cap.eval S+fixedP.eval S+printP.eval S+stageP.eval S+2
    omega
  have runtimeBound := Nat.mul_le_mul c (Nat.add_le_add_right p₁ (28*DT x.val.vars))
  have ht' : t≤boot.cap.eval S := ht
  have hr' : R≤boot.cap.eval S := hR
  have jbound : j≤P.eval S+walkCap k x.val*(P.eval S+28*DT x.val.vars) := by
    change m≤t+1+u at hm
    change j≤m+1+q at hj
    calc
      _ ≤ m+1+q := hj
      _ ≤ (t+1+u)+1+q := Nat.add_le_add_right (Nat.add_le_add_right hm 1) q
      _ ≤ (boot.cap.eval S+1+(fixedP.eval S+walks*(stageP.eval S+28*DT x.val.vars)))+1+printP.eval S :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right ht' 1) Tbound) 1) pq
      _ = (boot.cap.eval S+fixedP.eval S+printP.eval S+2)+walks*(stageP.eval S+28*DT x.val.vars) := by ring
      _ ≤ _ := Nat.add_le_add p₀ runtimeBound
  refine ⟨j,jbound,?_⟩
  apply space_mono out
  refine max_le (max_le ?_ ?_) ?_
  · exact hr'.trans (Nat.le_trans (by omega : boot.cap.eval S≤boot.cap.eval S+fixedP.eval S+printP.eval S+2)
      (p₀.trans (Nat.le_add_right _ _)))
  · apply max_le
    · exact hFix.trans (Nat.le_trans (by omega : fixedP.eval S≤boot.cap.eval S+fixedP.eval S+printP.eval S+2)
        (p₀.trans (Nat.le_add_right _ _)))
    · exact stage.2.trans (Nat.add_le_add_right p₁ _)
  · exact pq.trans (Nat.le_trans (by omega : printP.eval S≤boot.cap.eval S+fixedP.eval S+printP.eval S+2)
      (p₀.trans (Nat.le_add_right _ _)))

#print axioms sharp_outer_from_real_leaf
end ETHSharpOuter.SparseDfs.Flower


end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Composition at the canonical signed formula ABI: one fixed ordinary
solver from raw bitmap-row input to exact counting. Only the live canonical
source solver is a supplied subroutine; preprocessing, direct leaves, branch
search, sparse DFS, count accumulation and output are real checked code. -/
theorem sharp_outer_from_canonical (k : ℕ) (k₂ : 2≤k)
    (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ)
    (law : LeafRenderer.senderLeafLaw k D d DT DW) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ P : ResourcePoly,
      ∀ x : BoundedRaw k,
        let S:=x.val.input.length+1
        ∃ t≤P.eval S+(walkCap k x.val)*(P.eval S+28*DT x.val.vars),
          FileCall.Returns M o (Fields.word x.val.input) (Fields.word (exactCount x.val))
            t (P.eval S+28*DW x.val.vars) := by
  obtain ⟨E,e,Q,hE⟩:=LeafRenderer.physical_leaf_of_canonical D d DT DW law
  obtain ⟨M,o,P,run_⟩:=sharp_outer_from_real_leaf k k₂ E e _ _ hE
  let R:=ResourcePoly.plus P (.times (.constant 28) Q)
  refine ⟨M,o,R,?_⟩
  intro x
  let L:=x.val.input.length+1
  have pad : x.val.vars+1≤L := by
    change x.val.vars+1≤(Fields.unary (tally x.val.vars).length++
      (tally x.val.vars++records x.val.rows)).length+1
    simp only [List.length_append,tally,List.length_replicate]
    omega
  have q:=Q.mono pad
  obtain ⟨t,clock,result⟩:=run_ x
  have p : P.eval L≤R.eval L := by change _≤P.eval L+28*Q.eval L;omega
  have sub : P.eval L+28*(Q.eval (x.val.vars+1)+DT x.val.vars)≤R.eval L+28*DT x.val.vars := by
    change _≤P.eval L+28*Q.eval L+28*DT x.val.vars
    omega
  refine ⟨t,clock.trans (Nat.add_le_add p (Nat.mul_le_mul_left _ sub)),?_⟩
  apply space_mono result
  change P.eval L+28*(Q.eval (x.val.vars+1)+DW x.val.vars)≤P.eval L+28*Q.eval L+28*DW x.val.vars
  omega

#print axioms sharp_outer_from_canonical
end ETHSharpOuter.SparseDfs.Flower

end

