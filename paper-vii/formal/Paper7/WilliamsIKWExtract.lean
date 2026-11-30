import Paper7.WilliamsIKWObstacleCircuit
import Paper7.WilliamsIKWGlobalList

/-! If a false proof passes every generated challenge vector, a single
small ordinary C1 specifies the sparse tests on the grid which the
chosen multilinear extension passes with density at least 1 / rounds. -/
noncomputable section
namespace Paper7.WilliamsIKW.NW
open Finset CircuitEncoding Fiber Sampling Extension ReductionLanguages
def allowed {m Q:ℕ} [NeZero Q] (C:Circuit (Fin (Width m Q))) (u:Fin m→ZMod Q):Finset (ZMod Q):=
  Finset.univ.filter (fun y=>C.eval (payload u y))
theorem fin_injective (Q:ℕ) [NeZero Q]:Function.Injective (fin (Q:=Q)):=by
  intro a b h;have val:=congrArg Fin.val h
  exact (ZMod.natCast_zmod_val a).symm.trans ((congrArg (fun t:ℕ=>(t:ZMod Q)) val).trans (ZMod.natCast_zmod_val b))
theorem extracted {L:Language} (R:Protocol L) (x:Input) (no:¬L x) (Q:ℕ) [Fact Q.Prime]
    (q:2≤Q) (proof_:ProofBytes R.shape x.1 Q) {m k:ℕ} {T:Type} [Fintype T] [DecidableEq T]
    (rows:Round R.shape x.1→Fin m→T) (thin:∀i j:Round R.shape x.1,(j.val < i.val) → (common (rows i) (rows j)).card≤k)
    (f:Table m) (passes:∀z,accepted R.shape R.verifier x Q proof_ (responses rows (value f) z)):
    ∃C:Circuit (Fin (Width m Q)),
      C.gates≤(R.shape.rounds.at_ x.1*bits Q)*(11*2^(k*bits Q))+R.shape.boardSize.at_ (x.1+Q) ∧
      (∀u,(allowed C u).card≤R.shape.rootBound.at_ x.1) ∧
      f∈Global.candidates (allowed C) (R.shape.rounds.at_ x.1):=by
  classical
  obtain ⟨B,fee,small,bad⟩:=R.reject x no Q q proof_
  let H:=value (R:=ZMod Q) f
  let resp:=responses rows H
  let event:=fun (i:Round R.shape x.1) z=>resp z i∈forbidden B i (resp z)
  have hit:∀z,∃i,event i z:=fun z=>bad _ (passes z)
  obtain ⟨i,z,den⟩:=sliced rows event hit
  obtain ⟨C,cost,correct⟩:=obstruction_circuit rows H i z B (thin i)
  let act:=fun u=>resp (overwrite (rows i) z u)
  have law (u:Fin m→ZMod Q) (y:ZMod Q):y∈allowed C u ↔ fin y∈forbidden B i (act u):=by
    simp only [allowed,forbidden,mem_filter,mem_univ,true_and,correct];rfl
  have bound (u:Fin m→ZMod Q):(allowed C u).card≤R.shape.rootBound.at_ x.1:=by
    have incl:(allowed C u).image fin⊆forbidden B i (act u):=by
      intro j hj;obtain ⟨v,hv,rfl⟩:=mem_image.mp hj;exact (law u v).mp hv
    exact (card_image_of_injective _ (fin_injective Q)).symm.le.trans ((card_le_card incl).trans (small i _))
  have agrees_ (u:Fin m→ZMod Q):event i (overwrite (rows i) z u)↔H u∈allowed C u:=by
    rw [law];unfold event;change fin (H (project (rows i) (overwrite (rows i) z u)))∈_ ↔fin (H u)∈_
    rw [project_overwrite]
  have sum_:mean (fun u=>mark (event i (overwrite (rows i) z u)))=
      ((Global.hits (allowed C) f).card:ℝ)/((Q:ℝ)^m):=by
    simp_rw [propext (agrees_ _)]
    rw [card_mark];simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow]
    congr 3;ext u;simp [Global.hits,H]
  rw [sum_] at den
  let N:=R.shape.rounds.at_ x.1
  have dpos:0<(Q:ℝ)^m:=pow_pos (by exact_mod_cast (show 0<Q by omega)) _
  have natural:Q^m≤N*(Global.hits (allowed C) f).card:=by
    rw [←mul_div_assoc] at den
    have s:=(le_div_iff₀ dpos).mp den
    simp only [Fintype.card_fin,one_mul] at s;exact_mod_cast s
  have ser:span i.val Q≤N*bits Q:=Nat.mul_le_mul_right _ i.isLt
  refine ⟨C,cost.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ser) (fee i)),bound,?_⟩
  apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩;simpa only [ZMod.card] using natural
end Paper7.WilliamsIKW.NW
#print axioms Paper7.WilliamsIKW.NW.extracted
