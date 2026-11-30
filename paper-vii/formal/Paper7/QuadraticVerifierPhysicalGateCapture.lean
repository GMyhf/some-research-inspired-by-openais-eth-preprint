import Paper7.QuadraticVerifierPhysicalGatePrinter
import Paper7.NativeBinaryCopy

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def item (m : ℤ→Bool) (b i : ℕ):Option Bool:=if m (b+i*2:ℕ) then some (m (b+i*2+1:ℕ)) else none
def textAt (m : ℤ→Bool) (b n : ℕ):=(List.range n).filterMap (item m b)
def selectionAt (n base : Term k):FamilyFile.Selection k:=
  ⟨n,PairGrid.cell base.up (.var (Fin.last k)) 0,PairGrid.cell base.up (.var (Fin.last k)) 1⟩

theorem select_read (F : Family k) (n base : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    FamilyFile.result F (selectionAt n base) v m=textAt (rows 0 m (F.rows v)) (base.eval v) (n.eval v):=by
  let at_:=fun i=>(base.eval v+i*2,base.eval v+i*2+1)
  have pts:(selectionAt n base).pairs v=(List.range (n.eval v)).map at_:=by
    simp only [selectionAt,FamilyFile.Selection.pairs,PairGrid.cell,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,
      CounterCode.Stmt.Emitter.extend,Fin.lastCases_last,Nat.add_zero,at_]
  rw [FamilyFile.result,pts];exact PairGrid.scanned _ _ at_ _ (fun _ _=>rfl)

theorem text_equal (m p : ℤ→Bool) (b a n : ℕ) (h:∀i<n,item m b i=item p a i):textAt m b n=textAt p a n:=by
  unfold textAt;apply List.filterMap_congr;intro i hi;exact h i (List.mem_range.mp hi)
theorem truncated (m : ℤ→Bool) (b n N : ℕ) (h:n≤N) (zeros : ∀i,n≤ i→i<N→item m b i=none):
    textAt m b N=textAt m b n:=by
  induction N,h using Nat.le_induction with
  | base=>rfl
  | succ a ha ih=>
    have eq:=ih (fun i h1 h2=>zeros i h1 (Nat.lt_succ_of_lt h2))
    unfold textAt at eq ⊢
    rw [List.range_succ,List.filterMap_append,eq,List.filterMap_cons,zeros a ha (Nat.lt_succ_self _)]
    simp

def capture (cap n src dst : Term k):Family k:=
  .seq (zeroTemplate (cap.plus cap) dst) (copyTemplate (n.plus n) src dst)
theorem captured (cap n src dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (size : n.eval v≤cap.eval v)
    (space : dst.eval v+2*cap.eval v≤src.eval v):
    let out:=rows 0 m ((capture cap n src dst).rows v)
    textAt out (dst.eval v) (cap.eval v)=textAt m (src.eval v) (n.eval v) ∧ agree (dst.eval v) out m:=by
  let C:=cap.eval v;let N:=n.eval v;let a:=src.eval v;let b:=dst.eval v
  let mid:=rows 0 m (zeroRows (C+C) b);let out:=rows 0 mid (copyRows (N+N) a b)
  change b+2*C≤a at space;change N≤C at size
  have raw (i : ℕ):mid (a+i:ℕ)=m (a+i:ℕ):=map_outside _ _ _ _ _ _ _ (Or.inr (by omega))
  have fold_:=copy_value (N+N) a b mid (Or.inr (by omega))
  have entry_ (i : ℕ) (hi:i<N+N):out (b+i:ℕ)=m (a+i:ℕ):=(paired_views _ _ _ _ _ fold_ i hi).trans (raw i)
  have zero_:view mid b (C+C)=List.replicate (C+C) false:=(zero_value (C+C) b m).trans (low_zero _) 
  have empty_ (i : ℕ) (lo:N+N≤ i) (up:i<C+C):out (b+i:ℕ)=false:=
    (copy_other _ _ _ _ _ (Or.inr (by omega))).trans ((byte_view _ _ _ _ zero_ i up).trans (fill_byte _ _))
  have same:rows 0 m ((capture cap n src dst).rows v)=out:=by simp only [capture,Family.rows,rows_append,zero_template,copy_template,Term.plus,Term.eval,Bin.eval];rfl
  rw [same];constructor
  · change textAt out b C=textAt m a N
    rw [truncated out b N C size (fun i lo hi=>by unfold item;rw [empty_ (i*2) (by omega) (by omega)];rfl)]
    apply text_equal;intro i hi
    unfold item;rw [entry_ (i*2) (by omega),show b+i*2+1=b+(i*2+1) by omega,entry_ (i*2+1) (by omega),Nat.add_assoc]
  · intro j hj;exact (copy_other _ _ _ _ _ (Or.inl hj)).trans (map_outside _ _ _ _ _ _ _ (Or.inl hj))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.captured
