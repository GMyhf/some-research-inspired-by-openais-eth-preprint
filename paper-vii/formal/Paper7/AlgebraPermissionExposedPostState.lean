import Paper7.AlgebraPermissionExposedReplyPrefix
import Paper7.AlgebraPermissionExposedFreshRun
import Paper7.AlgebraPermissionExposedOccurrenceCounter
import Paper7.AlgebraPermissionExposedOriginalCountFile

/-! A single ordinary postprocessor takes the original signed CNF and
the grid of normalized reply words. It derives h from their original
formula file, computes every Cramer coefficient, restores all unused
variable choices and returns the full n+1 bits of the original count. -/
set_option maxHeartbeats 2200000
namespace Paper7.PermissionExposedPostState
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedSourceFlags PermissionExposedOriginalCount
  PermissionTransferPublicSchedule PermissionTransferTables PermissionTransferGramOriginal PermissionTransferCombined
  PermissionTransferReadSource NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

def baseT:Term 4:=W.plus L
def answerT:Term 4:=dstT.plus (X.times W)
def endT:Term 4:=answerT.plus W
def recover:Family 4:=PermissionExposedOccurrenceCounter.select_ B M L
  (PermissionExposedReplyPrefix.whole (CircuitLanguages.Preparation.ResidueSlices.index 4) baseT.up W.up)
def family:Family 4:=.seq recover (PermissionExposedFreshRun.run PermissionExposedOriginalCount.program baseT endT)
def blanks (n:ℕ):=List.replicate (n+1) false
def input {n:ℕ} (F:CNF (Fin n)) (Y:PermissionTransferRank.Sample (Fintype.card (Position F))→ℤ):List Bool:=
  (blanks n++write F)++PermissionTransferPublicFile.payload (Fintype.card (Position F)) Y

theorem views_agree (m a:ℤ→Bool) (N:ℕ) (same:view m 0 N=view a 0 N):agree N m a:=by
  rw [view_ofFn,view_ofFn,List.ofFn_inj] at same
  exact fun i hi=>by simpa only [Nat.zero_add] using congrFun same ⟨i,hi⟩

theorem fields {n:ℕ} (F:CNF (Fin n)) (Y:PermissionTransferRank.Sample (Fintype.card (Position F))→ℤ):
    let h:=Fintype.card (Position F);let m:=memory (input F Y);let b:=n+1+(write F).length
    view m (n+1) (write F).length=write F ∧
    ∀i<nrow h,view m (b+w_ h*i) (w_ h)=encode (w_ h) (data_ h Y i:FinitePrecision.Word (w_ h)):=by
  let H:=Fintype.card (Position F);let old:=blanks n++write F;let ys:=PermissionTransferPublicFile.payload H Y
  have headLen:old.length=n+1+(write F).length:=by simp only [old,blanks,List.length_append,List.length_replicate]
  constructor
  · simpa only [blanks,List.length_replicate] using (show view (memory (input F Y)) (blanks n).length (write F).length=write F from
      PermissionExposedInputFile.at_slice (blanks n) (write F) ys)
  · intro i hi
    have equal (j:ℕ):memory (input F Y) (old.length+j:ℕ)=memory ys j:=appended old ys j
    have view_:=PermissionExposedReplyPrefix.window _ _ old.length (w_ H*i) (w_ H) equal
    rw [headLen] at view_
    apply view_.trans
    have q:=PermissionCoordinateInput.field (w_ H) (nrow H) 0 i (fun j=>(data_ H Y j:FinitePrecision.Word (w_ H))) (memory ys) hi (memory_view ys)
    simpa only [Nat.zero_add] using q

theorem recovered {n:ℕ} (F:CNF (Fin n)) (Y:PermissionTransferRank.Sample (Fintype.card (Position F))→ℤ) (x:ℕ)
    (bound:x≤2^(Fintype.card (Position F)))
    (relation:let h:=Fintype.card (Position F);sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h Y)=PermissionTransferCramer.den h*(x:ℤ)):
    let v:=dim F;let m:=memory (input F Y);let out:=rows 0 m (recover.rows v)
    agree (baseT.eval v) out (memory (PermissionExposedOriginalCount.payload F x)):=by
  let H:=Fintype.card (Position F);let v:=dim F;let m:=memory (input F Y)
  let b:=n+1+(write F).length;let xs:=PermissionExposedOriginalCount.payload F x
  have base:baseT.eval v=b:=rfl
  have w:W.eval v=n+1:=rfl
  have sz:xs.length=b:=by simp only [xs,PermissionExposedOriginalCount.payload,List.length_append,BitStream.low_length,List.length_nil,Nat.add_zero,b]
  have rows_:=PermissionExposedOccurrenceCounter.picked F B M L
    (PermissionExposedReplyPrefix.whole (CircuitLanguages.Preparation.ResidueSlices.index 4) baseT.up W.up) v rfl rfl rfl
  let eh:=extend v H;let ec:=extend eh (ncol H)
  have hc:(CircuitLanguages.Preparation.ResidueSlices.index 4).up.eval ec=H:=by rw [Term.lifted];rfl
  have cc:(Term.var (Fin.last 5)).eval ec=ncol H:=by simp only [ec,Term.eval,extend,Fin.lastCases_last]
  have bb:baseT.up.up.eval ec=b:=(Term.lifted ..).trans ((Term.lifted ..).trans base)
  have ww:W.up.up.eval ec=n+1:=(Term.lifted ..).trans ((Term.lifted ..).trans w)
  have given:=fields F Y
  have rec_:=PermissionExposedReplyPrefix.run (CircuitLanguages.Preparation.ResidueSlices.index 4).up (.var (Fin.last 5))
    baseT.up.up W.up.up ec m x (data_ H Y) (by rw [hc,cc]) (by rw [bb,ww];dsimp [b];omega)
    (by rwa [hc]) (by rwa [hc]) (by rw [hc,bb];exact given.2)
  have included:recover.rows v=(PermissionExposedReplyPrefix.body (CircuitLanguages.Preparation.ResidueSlices.index 4).up
    (.var (Fin.last 5)) baseT.up.up W.up.up).rows ec:=by
    rw [show recover.rows v=_ from rows_,PermissionExposedReplyPrefix.whole,cols];rfl
  rw [←included,ww,bb] at rec_
  let out:=rows 0 m (recover.rows v)
  have qr:view out (n+1) (write F).length=write F:=by
    apply Eq.trans _ given.1
    simp only [view_ofFn];apply congrArg List.ofFn;funext i
    exact rec_.2 _ (by omega) (by dsimp [b];have:=i.isLt;omega)
  have whole:view out 0 b=xs:=by
    change view out 0 ((n+1)+(write F).length)=_
    rw [view_append,Nat.zero_add,rec_.1,qr];rfl
  change agree b out (memory xs)
  apply views_agree
  rw [whole,←sz];exact (memory_view xs).symm

theorem value {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (Y:PermissionTransferRank.Sample (Fintype.card (Position F))→ℤ)
    (bound:PermissionExposedModelCount.core F≤2^(Fintype.card (Position F)))
    (relation:let h:=Fintype.card (Position F);sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h Y)=PermissionTransferCramer.den h*(PermissionExposedModelCount.core F:ℤ)):
    view (rows 0 (memory (input F Y)) (family.rows (dim F))) (addr F) (n+1)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let v:=dim F;let xs:=PermissionExposedOriginalCount.payload F (PermissionExposedModelCount.core F)
  let R:=rows 0 (memory (input F Y)) (recover.rows v)
  have sz:baseT.eval v=xs.length:=by
    change n+1+(write F).length=_
    simp only [xs,PermissionExposedOriginalCount.payload,List.length_append,BitStream.low_length,List.length_nil,Nat.add_zero]
  have prep:=recovered F Y _ bound relation;change agree (baseT.eval v) R (memory xs) at prep
  have all_:=PermissionExposedFreshRun.fresh PermissionExposedOriginalCount.program baseT endT v R xs sz (sz ▸ prep)
  apply Eq.trans _ (exact_count F three)
  simp only [family,Family.rows,rows_append,view_ofFn]
  apply congrArg List.ofFn;funext j
  apply all_
  simp only [endT,answerT,Term.plus,Term.times_value,Term.eval,Bin.eval]
  exact Nat.add_lt_add_left j.isLt (addr F)

#print axioms recovered
#print axioms value
end Paper7.PermissionExposedPostState
