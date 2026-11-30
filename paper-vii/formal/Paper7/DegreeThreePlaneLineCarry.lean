import Paper7.DegreeThreePlanePhaseLine

/-! A transported address that misses the k+1 source pairs is fixed.
The first left entry and last right entry acquire the precise chosen
outer exits of their respective ladders. Fresh exits cannot be cut
again because all k+1 requests name older slots. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical

theorem carry_unused (m e:ℕ) (qs:List (ℕ×ℕ)) (no:∀q∈qs,e≠q.1 ∧ e≠q.2):carry m e qs=e:=by
  induction qs generalizing m with
  | nil=>rfl
  | cons q qs ih=>
    obtain ⟨a,b⟩:=no q List.mem_cons_self
    rcases q with ⟨l,r⟩
    rw [carry,sideAddress,if_neg a,if_neg b]
    exact ih _ (fun q h=>no q (List.mem_cons_of_mem _ h))
theorem carry_append (m e:ℕ) (xs ys:List (ℕ×ℕ)):
    carry m e (xs++ys)=carry (m+14*xs.length) (carry m e xs) ys:=by
  induction xs generalizing m e with
  | nil=>simp [carry]
  | cons j xs ih=>
    rcases j with ⟨a,b⟩;simp only [List.cons_append,carry,List.length_cons,ih]
    apply congrArg (fun k=>carry k _ ys);omega

theorem row_lt {m a b k:ℕ} (aa:a<m) (bb:b<m) (i:Fin (k+1)):
    (row m a b k i).1<m+4*k ∧ (row m a b k i).2<m+4*k:=by
  have hi:=i.isLt;dsimp [row,firstSlot,lastSlot];split_ifs <;>omega

def traffic (m a b k e:ℕ):ℕ:=carry (m+4*k) e (List.ofFn (row m a b k))

theorem traffic_miss {m a b k e:ℕ} (no:∀i:Fin (k+1),e≠(row m a b k i).1 ∧ e≠(row m a b k i).2):
    traffic m a b k e=e:=by
  apply carry_unused;intro q h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact no i

theorem traffic_old {m a b k e:ℕ} (bound:e<m) (na:e≠a) (nb:e≠b):traffic m a b k e=e:=by
  apply traffic_miss;intro i;dsimp [row,firstSlot,lastSlot];split_ifs <;>omega

theorem traffic_split {m a b k:ℕ} (aa:a<m) (bb:b<m) (j:ℕ) (bnd:j<k) (side:Bool):
    traffic m a b k (m+4*j+(if side then 3 else 0))=m+4*j+(if side then 3 else 0):=by
  apply traffic_miss;intro i;have hi:=i.isLt
  dsimp [row,firstSlot,lastSlot];cases side <;>split_ifs <;>omega

theorem traffic_first {m a b k:ℕ} (aa:a<m) (bb:b<m):traffic m a b k a=m+4*k+1:=by
  unfold traffic;rw [List.ofFn_succ,carry]
  have step:sideAddress (m+4*k) (row m a b k 0).1 (row m a b k 0).2 a=m+4*k+1:=by simp [sideAddress,row,firstSlot]
  rw [step];apply carry_unused
  intro q h;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h;obtain ⟨l,r⟩:=row_lt aa bb j.succ;constructor <;>omega

theorem traffic_last {m a b k:ℕ} (_aa:a<m) (bb:b<m) (ne:a≠b):traffic m a b k b=m+4*k+14*k+3:=by
  unfold traffic;rw [List.ofFn_succ',List.concat_eq_append,carry_append,List.length_ofFn]
  have old:carry (m+4*k) b (List.ofFn (fun j:Fin k=>row m a b k j.castSucc))=b:=by
    apply carry_unused;intro q h;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
    have hi:=j.isLt;dsimp [row,firstSlot,lastSlot];change (b≠if j.val=0 then _ else _) ∧ b≠if j.val=k then _ else _
    split_ifs <;>omega
  rw [old,carry,carry,sideAddress]
  have nb:b≠(row m a b k (Fin.last k)).1:=by dsimp [row,firstSlot];split_ifs <;>omega
  have last_:(row m a b k (Fin.last k)).2=b:=by simp [row,lastSlot]
  rw [if_neg nb,last_,if_pos rfl]
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.traffic_first
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.traffic_last
