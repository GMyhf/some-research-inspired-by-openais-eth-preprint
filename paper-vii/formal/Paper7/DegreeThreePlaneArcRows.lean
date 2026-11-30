import Paper7.DegreeThreePlaneArcBanks

/-! Each of the k+1 ladders reads precisely its earlier terminal
or the two endpoints of the corresponding split. This determines
both ends of every new physical ladder slot. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank
open PlaneCross Trace
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
theorem request_at {A:Type} (xs:List A) (i:ℕ) (d:A) (h:i<xs.length):xs.getD i d=xs[i]:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h];rfl

theorem num_coords (C:Code L) (ps:List (Wired.Pair L)):(coordinates C ps).length=ps.length:=by
  induction ps generalizing C with
  | nil=>rfl
  | cons x ps ih=>simp only [coordinates,List.length_cons,ih]

theorem line_new (C:Code L) (ps:List (Wired.Pair L)) (i:ℕ) (hi:i<ps.length)
    (small:∀x∈coordinates C ps,x.1<C.m ∧ x.2<C.m) (v:Fin 14):
    let q:=(coordinates C ps).getD i (0,0)
    ends (compileCode C ps) (C.m+14*i+v.val)=xorEnds (C.n+8*i) (ends C q.1) (ends C q.2) v:=by
  induction ps generalizing C i with
  | nil=>cases hi
  | cons p ps ih=>
    let N:=xorCode C p.val.1 p.val.2
    cases i with
    | zero=>
      change ends (compileCode N ps) (C.m+14*0+v.val)=_
      rw [Nat.mul_zero,Nat.add_zero,line_old N ps _ (by change C.m+v.val<C.m+14;have:=v.isLt;omega)]
      simpa only [coordinates,List.getD_cons_zero,Nat.mul_zero,Nat.add_zero] using link_new C p.val.1 p.val.2 v
    | succ i=>
      have clo:∀x∈coordinates N ps,x.1<C.m ∧ x.2<C.m:=fun x h=>small x (List.mem_cons_of_mem _ h)
      have bigger:∀x∈coordinates N ps,x.1<N.m ∧ x.2<N.m:=by
        intro x hx;obtain ⟨a,b⟩:=clo x hx;change x.1<C.m+14 ∧ x.2<C.m+14;omega
      have hi':i<ps.length:=by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
      let q:=(coordinates N ps).getD i (0,0)
      have mem:q∈coordinates N ps:=by unfold q;rw [request_at _ _ _ (by rw [num_coords];exact hi')];exact List.getElem_mem _
      obtain ⟨qa,qb⟩:=clo q mem
      have eq:=ih N i hi' bigger
      change ends (compileCode N ps) (N.m+14*i+v.val)=xorEnds (N.n+8*i) (ends N q.1) (ends N q.2) v at eq
      rw [link_old C _ _ _ qa,link_old C _ _ _ qb] at eq
      have em:N.m+14*i+v.val=C.m+14*(i+1)+v.val:=by change C.m+14+14*i+v.val=_;omega
      have en:N.n+8*i=C.n+8*(i+1):=by change C.n+8+8*i=_;omega
      rw [em,en] at eq
      exact eq

def diamondArc (n i:ℕ):Arc:=(n+2*i,n+2*i+1)
def fromArc (n:ℕ) (a:Arc) (i:ℕ):Arc:=if i=0 then a else diamondArc n (i-1)
def toArc (n:ℕ) (b:Arc) (k i:ℕ):Arc:=if i=k then b else diamondArc n i

theorem left_end (R:View W C) (tr:ℕ→L) (k:ℕ) (f:Fresh tr k) (a:ℕ) (bound:a<C.m) (i:Fin (k+1)):
    ends (deckCode C tr k) (firstSlot C.m a i.val)=fromArc C.n (ends C a) i.val:=by
  by_cases z:i.val=0
  · rw [firstSlot,fromArc,if_pos z,if_pos z,deck_old _ _ _ _ bound]
  · rw [firstSlot,fromArc,if_neg z,if_neg z]
    have own:i.val-1<k:=by have:=i.isLt;omega
    exact deck_new R tr k (i.val-1) own f 2
theorem right_end (R:View W C) (tr:ℕ→L) (k:ℕ) (f:Fresh tr k) (b:ℕ) (bound:b<C.m) (i:Fin (k+1)):
    ends (deckCode C tr k) (lastSlot C.m b k i.val)=toArc C.n (ends C b) k i.val:=by
  by_cases z:i.val=k
  · rw [lastSlot,toArc,if_pos z,if_pos z,deck_old _ _ _ _ bound]
  · rw [lastSlot,toArc,if_neg z,if_neg z]
    have own:i.val<k:=by have:=i.isLt;omega
    exact deck_new R tr k i.val own f 1

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank.line_new
