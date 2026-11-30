import Paper7.DenseIndexedEvaluator

/-! The number of executed indexed word operations bounds the Boolean
schoolbook schedule, including both complete dense-bank input windows,
the shared marginal caches, all edge products, the public inverse and
the final public output shift. -/
noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile ProductContraction FinitePrecision
open scoped BigOperators

def work (x : Request) := (eval_ x).ops*(30*(x.graph.width+1)^2)+x.graph.width
def target (x : Request) (Δ : ℕ) := Δ*LX x.graph+x.graph.colors*x.graph.edges+
  x.D*(Δ+Nat.clog 2 (x.graph.width+1))+1

theorem degrees {x : Request} (S : x.SideOf) (p : x.LocalPromise S) (v : Fin S.vertices) : 0<S.arity v := by
  have h:=p.incident v
  rwa [Fintype.card_congr (S.coord v),Fintype.card_fin] at h

theorem visits_bound (x : Request) (h : x.Promise) (Δ : ℕ)
    (left : ∀v,x.graph.left.arity v≤Δ) (right : ∀v,x.graph.right.arity v≤Δ) :
    (eval_ x).ops≤20*target x Δ := by
  unfold eval_
  split
  next zero=>change 1≤20*target x Δ;have pos:0<target x Δ:=Nat.zero_lt_succ _;omega
  next nonempty=>
    let G:=x.direct
    let big:=Nat.clog 2 (x.graph.width+1)
    have pl : ∀v,0<G.left.arity v ∧ G.left.arity v≤Δ:=fun v=>⟨degrees _ h.left v,left v⟩
    have pr : ∀v,0<G.right.arity v ∧ G.right.arity v≤Δ:=fun v=>⟨degrees _ h.right v,right v⟩
    have lc:=cache_price G.left Δ G.positive pl
    have rc:=cache_price G.right Δ G.positive pr
    have ld:=denom_price G.left Δ (fun v=>(pl v).2)
    have rd:=denom_price G.right Δ (fun v=>(pr v).2)
    have nr:=num_price G
    have d : 0<x.D:=Nat.pos_of_ne_zero nonempty
    have maxpos : 0<Δ:=by
      by_cases l:0<G.left.vertices
      · exact (pl ⟨0,l⟩).1.trans_le (pl ⟨0,l⟩).2
      · have r0:0<G.right.vertices:=by change 0<G.left.vertices+G.right.vertices at d;omega
        exact (pr ⟨0,r0⟩).1.trans_le (pr ⟨0,r0⟩).2
    have logle:Newton.rounds x.r≤big:=Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.sub_le ..) 1)
    have words : LX G≤Δ*LX G := Nat.le_mul_of_pos_left _ maxpos
    have dlog : big≤x.D*big := Nat.le_mul_of_pos_left _ d
    have ddeg : x.D≤x.D*Δ := Nat.le_mul_of_pos_right _ maxpos
    change 2*LX G+(sideCache G.left).ops+(sideCache G.right).ops+
      (denominator_ G.left (tau _)).ops+(denominator_ G.right (tau _)).ops+
      (numerator_ G (portWord G.left) (portWord G.right)).ops+(inv_ _ (Newton.rounds x.r)).ops+2≤_
    rw [inv_cost]
    change _≤20*(Δ*LX G+G.colors*G.edges+x.D*(Δ+big)+1)
    change big≤(G.left.vertices+G.right.vertices)*big at dlog
    change G.left.vertices+G.right.vertices≤(G.left.vertices+G.right.vertices)*Δ at ddeg
    change _≤20*(Δ*LX G+G.colors*G.edges+(G.left.vertices+G.right.vertices)*(Δ+big)+1)
    dsimp only [LX] at words ⊢
    nlinarith only [lc,rc,ld,rd,nr,words,dlog,ddeg,logle]

theorem schoolbook (x : Request) (h : x.Promise) (Δ : ℕ)
    (left : ∀v,x.graph.left.arity v≤Δ) (right : ∀v,x.graph.right.arity v≤Δ) :
    answer x=NativeBinary.encode x.graph.width (x.Z : Word x.graph.width) ∧
    work x≤2401*target x Δ*x.graph.width^2 := by
  refine ⟨original x h,?_⟩
  have p0:=x.graph.bits
  have s:x.graph.width+1≤2*x.graph.width:=by omega
  have rate:(x.graph.width+1)^2≤4*x.graph.width^2:=(Nat.pow_le_pow_left s 2).trans_eq (by ring)
  have upper:=Nat.mul_le_mul (visits_bound x h Δ left right) (Nat.mul_le_mul_left 30 rate)
  have tpos:0<target x Δ:=Nat.zero_lt_succ _
  have p_le:x.graph.width≤target x Δ*x.graph.width^2:=calc
    _ ≤ x.graph.width^2 := by nlinarith only [p0]
    _ ≤ _ := Nat.le_mul_of_pos_left _ tpos
  unfold work;nlinarith only [upper,p_le]

end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.schoolbook
