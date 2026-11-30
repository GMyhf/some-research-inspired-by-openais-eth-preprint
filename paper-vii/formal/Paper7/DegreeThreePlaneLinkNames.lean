import Paper7.DegreeThreePlaneTraceSteps

/-! On pairwise disjoint original label endpoints, sequential XORs
read the unchanged source slot at every request. General continuation
addresses follow a literal two-cut scan of those same numeric pairs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
def Disjoint (p q:Wired.Pair L):Prop:=q.val.1≠p.val.1 ∧ q.val.1≠p.val.2 ∧ q.val.2≠p.val.1 ∧ q.val.2≠p.val.2
def coordinates (C:Code L):(ps:List (Wired.Pair L))→List (ℕ×ℕ)
  | []=>[]
  | p::ps=>(C.mark p.val.1,C.mark p.val.2)::coordinates (xorCode C p.val.1 p.val.2) ps
theorem linking (C:Code L) (ps:List (Wired.Pair L)):links C ps=(coordinates C ps).map (fun q=>.link q.1 q.2):=by
  induction ps generalizing C with
  | nil=>rfl
  | cons p ps ih=>simp only [links,coordinates,List.map_cons,ih]

theorem xor_keep (R:View W C) (p:Wired.Pair L) (l:L) (a:l≠p.val.1) (b:l≠p.val.2):
    (xorCode C p.val.1 p.val.2).mark l=C.mark l:=by
  change (if _ then _ else if _ then _ else C.mark l)=_
  rw [if_neg (fun h=>a (mark_inj R h)),if_neg (fun h=>b (mark_inj R h))]

theorem coordinates_disjoint (R:View W C) (ps:List (Wired.Pair L)) (free:ps.Pairwise Disjoint):
    coordinates C ps=ps.map (fun p=>(C.mark p.val.1,C.mark p.val.2)):=by
  induction ps generalizing W C with
  | nil=>rfl
  | cons p ps ih=>
    obtain ⟨apart,rest⟩:=List.pairwise_cons.mp free
    rw [coordinates,ih (xorView R p) rest,List.map_cons]
    apply congrArg (List.cons _);apply List.map_congr_left
    intro q e;obtain ⟨a,b,c,d⟩:=apart q e
    exact Prod.ext (xor_keep R p _ a b) (xor_keep R p _ c d)

def sideAddress (m a b e:ℕ):ℕ:=if e=a then m+1 else if e=b then m+3 else e
def carry (m e:ℕ):List (ℕ×ℕ)→ℕ
  | []=>e
  | (a,b)::ps=>carry (m+14) (sideAddress m a b e) ps

theorem stepped (R:View W C) (p:Wired.Pair L) (e:W.E):
    (xorView R p).e (Tails.stepEmb (W.signal p.val.1) (W.signal p.val.2) (LineTails.side W p true true) e)=
      sideAddress C.m (C.mark p.val.1) (C.mark p.val.2) (R.e e):=by
  rw [R.mark p.val.1,R.mark p.val.2]
  change appended C.m _ (Tails.step _ _ _ e)=_
  unfold Tails.step sideAddress
  by_cases a:e=W.signal p.val.1
  · rw [dif_pos a,if_pos (congrArg R.e a)];simp only [LineTails.side,ite_self,Tails.ap,if_true];rfl
  by_cases b:e=W.signal p.val.2
  · rw [dif_neg a,dif_pos b,if_neg (fun h=>a (R.e_inj h)),if_pos (congrArg R.e b)]
    simp only [LineTails.side,ite_self,Tails.bp,if_true];rfl
  · rw [dif_neg a,dif_neg b,if_neg (fun h=>a (R.e_inj h)),if_neg (fun h=>b (R.e_inj h))];rfl

theorem run_extent (R:View W C) (p:Wired.Pair L) (ps:List (Wired.Pair L)) (e:W.E):
    (compileView R (p::ps)).e ((LineTails.run W true true p ps).extent e)=carry C.m (R.e e) (coordinates C (p::ps)):=by
  induction ps generalizing W C p with
  | nil=>exact stepped R p e
  | cons q qs ih=>
    let v:=Tails.stepEmb (W.signal p.val.1) (W.signal p.val.2) (LineTails.side W p true true) e
    have next:=ih (xorView R p) q v
    change (compileView (xorView R p) (q::qs)).e ((LineTails.run (W.step p) true true q qs).extent v)=_
    rw [next];unfold v;rw [stepped];rfl

theorem run_beam (R:View W C) (p:Wired.Pair L) (ps:List (Wired.Pair L)) (j:Fin 4):
    (compileView R (p::ps)).e ((LineTails.run W true true p ps).beam j)=C.m+14*ps.length+(rung j).val:=by
  induction ps generalizing W C p with
  | nil=>rfl
  | cons q qs ih=>
    change (compileView (xorView R p) (q::qs)).e ((LineTails.run (W.step p) true true q qs).beam j)=_
    rw [ih];change C.m+14+14*qs.length+_=_;rw [List.length_cons];omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.run_extent
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.run_beam
