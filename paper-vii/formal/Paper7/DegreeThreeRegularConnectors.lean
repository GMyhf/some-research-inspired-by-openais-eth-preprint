import Paper7.DegreeThreeRegularProfile
import Paper7.DegreeThreeRegularPlacement
import Paper7.DegreeThreeRegularTour

/-! The three exceptional actual vertex IDs identify exactly the
source ring connectors. Its two successive closing arcs were
never offered to a crossing replacement. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open PlaneDrawing PlaneDrawing.Numeric PlaneDrawing.OuterSkeleton PlaneDrawing.RegularPlacement PlaneCross
open scoped Classical
variable {n m:ℕ} {T:ExactTable n m} (P:Located T)
def pins:Fin 3↪(Occurrence.crossed T).net.V where
  toFun i:=(P.names (Base.connector i)).choose
  inj' i j eq:=by
    have hi:=(P.names (Base.connector i)).choose_spec.2
    have hj:=(P.names (Base.connector j)).choose_spec.2
    exact Sum.inr.inj (Sum.inr.inj (Site.base.inj (hi.symm.trans ((congrArg P.wires.vertex eq).trans hj))))
theorem pin_id (j:Fin 3):(Numeric.crossed T).view.v (pins P j)=n*2+(m*12+j.val):=
  ((P.names (Base.connector j)).choose_spec.1).trans (Base.id_connector _)
theorem pin_at (j:Fin 3):P.wires.vertex (pins P j)=.base (Base.connector j):=(P.names (Base.connector j)).choose_spec.2
theorem exactly_these (v:(Occurrence.crossed T).net.V):
    selected (Base.N n m) ((Numeric.crossed T).view.v v)↔∃j,pins P j=v:=by
  constructor
  · rintro ⟨lo,hi⟩;let s:=(Numeric.crossed T).view.v v
    change Base.N n m-3≤s at lo;change s<Base.N n m at hi
    unfold Base.N at lo hi
    let j:Fin 3:=⟨s-(n*2+m*12),by omega⟩
    refine ⟨j,(Numeric.crossed T).view.v_inj ?_⟩
    rw [pin_id];change n*2+(m*12+(s-(n*2+m*12)))=s;omega
  · rintro ⟨j,rfl⟩;unfold selected Base.N;rw [pin_id];have:=j.isLt;omega
theorem untouched (j:Fin 3) (l:Base.Label n m):
    (Sum.inl (Base.connector j):Base.Edge n m)≠(Base.wired n m).signal l:=by
  intro eq;have s:=congrArg (Base.graph n m).src eq
  rcases l with w|⟨u,k⟩
  · change Base.connector j=Base.variable_ w 0 at s;cases s
  · change Base.connector j=(Base.graph n m).src (Base.clauseSignal u k) at s
    rw [Base.clause_signal_source] at s;cases s
theorem next_pin (i:Fin 2):(Occurrence.crossed T).net.G.adjacent (pins P i.castSucc) (pins P i.succ):=by
  let e:Base.Edge n m:=.inl (Base.connector i.castSucc)
  let g:=(Occurrence.crossed T).net.G;let f:=(Occurrence.crossed T).ports e
  have both:=P.permanent e (untouched i.castSucc)
  change (P.wires.vertex (g.src f),P.wires.vertex (g.dst f))=
    (.base (Base.connector i.castSucc),.base (Base.next (fun _=>0) (Base.connector i.castSucc))) at both
  rw [Base.connector_next] at both
  exact ⟨f,P.wires.vertex.injective ((Prod.mk.inj both).1.trans (pin_at P i.castSucc).symm),
    P.wires.vertex.injective ((Prod.mk.inj both).2.trans (pin_at P i.succ).symm)⟩
theorem unique_successor {A E:Type} [Finite E] (g:Graph A E) (loop:g.Loopless) (v:A)
    (both:Through g v) (size:g.Degree v=2) (y z:A) (a:g.adjacent v y) (b:g.adjacent v z):y=z:=by
  obtain ⟨⟨out,leaves⟩,⟨hit,arrives⟩⟩:=both
  have d:0<Nat.card (In_ g v):=Nat.card_pos_iff.mpr ⟨⟨⟨hit,arrives⟩⟩,inferInstance⟩
  have all_:=Nat.card_congr (sides g loop v);rw [Nat.card_sum] at all_
  change Nat.card (g.Incident v)=2 at size
  have pos:0<Nat.card (Out g v):=Nat.card_pos_iff.mpr ⟨⟨⟨out,leaves⟩⟩,inferInstance⟩
  have card_:Nat.card (Out g v)=1:=by omega
  have one:Subsingleton (Out g v):=(Nat.card_eq_one_iff_unique.mp card_).1
  obtain ⟨e,he,ey⟩:=a;obtain ⟨f,hf,fz⟩:=b
  have eq:e=f:=congrArg Subtype.val (one.allEq (⟨e,he⟩:Out g v) ⟨f,hf⟩)
  exact ey.symm.trans ((congrArg g.dst eq).trans fz)
theorem two (j:Fin 3):(Occurrence.crossed T).net.G.Degree (pins P j)=2:=by
  rw [(original T).degree,if_pos ((exactly_these P _).mpr ⟨j,rfl⟩)]
def chain:Fan.Chain (Occurrence.crossed T).net.G where
  c:=pins P
  first_:=next_pin P 0
  second_:=next_pin P 1
  unique0 v e:=unique_successor _ (original T).loop _ ((original T).through _) (two P 0) v _ e (next_pin P 0)
  unique1 v e:=unique_successor _ (original T).loop _ ((original T).through _) (two P 1) v _ e (next_pin P 1)
theorem degrees:∀v,(Fan.graph (Occurrence.crossed T).net.G (pins P)).Degree v=3:=by
  rintro (v|i)
  · rw [Fan.degree_old,Fan.multiple _ (pins P).injective,(original T).degree,exactly_these P v]
    by_cases has:∃i,pins P i=v <;>simp [has]
  · have eq:i=0:=Subsingleton.elim _ _;subst i;exact Fan.degree_apex _ _
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.chain
#print axioms Paper7.DegreeThreeHamiltonian.Regular.degrees
