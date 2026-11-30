import Paper7.OrdinaryMenuLiteralNames
import Paper7.OrdinaryMenuLabelHistory
import Paper7.AlgebraPermissionUniversalSchedule
import Paper7.NativePhysicalGraphBytes
/-! Every old half edge is printed directly from the indexed width-three
formula. Even positions name variable endpoints and odd positions name the
literal's own clause. The graph chooser therefore receives the original
entity at both ends of every subdivided incidence. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeGraphLabels NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphTrial
open CircuitEncoding.Code CNFCloning SourceFormula NativeMoment
open scoped Classical
attribute [local irreducible] Prints Computes

def s0(p:Formula):ℕ:=p.n+p.m
def lam(p:Formula):ℕ:=PermissionUniversalSchedule.depth (s0 p) (length_ p)
def ar(p:Formula):ℕ:=2*(lam p/131072)
def M0(p:Formula):ℕ:=length_ p*2
def wire(p:Formula):Fin (M0 p)≃Position p.F×Bool:=finProdFinEquiv.symm.trans ((places p).name.prodCongr finTwoEquiv)
def left(p:Formula)(j:Fin (M0 p)):Fin (s0 p):=finSumFinEquiv (sideOwner p.F (wire p j))
def right(p:Formula)(j:Fin (M0 p)):Fin (length_ p):=(places p).name.symm (wire p j).1
def old(p:Formula):LabelFiles.Graph where
  E:=M0 p
  V:=s0 p
  B:=length_ p
  a:=ar p
  x:=left p
  y:=right p
  fits:=by
    have l:= (PermissionUniversalSchedule.sizes (s0 p) (length_ p)).2.2
    have q:6*ar p≤lam p:=by unfold ar;omega
    have bound:=Nat.pow_le_pow_right (show 0<2 by decide) q
    have W_:W (ar p)=2^(6*ar p):=(pow_mul (2:ℕ) 6 _).symm
    rw [W_];apply bound.trans
    change 2^(lam p)<128*(s0 p+2*length_ p+2) at l
    unfold M0;omega

theorem old_size:Num source s0:=Capped.totalize (plus n_.computes rows_.computes)
theorem wires_:Num source M0:=Capped.totalize (mul occurrences.computes (const source 2))
theorem clock_:Num source lam:=by
  have arguments:=Capped.totalize (mul (const source 64) (plus (plus old_size.computes (mul (const source 2) occurrences.computes)) (const source 2)))
  exact NativePublicNumbers.logarithm_from source (fun p=>64*(s0 p+2*length_ p+2)) (fun p=>Nat.mul_pos (by decide) (by omega : 0<s0 p+2*length_ p+2)) arguments
theorem dim_:Num source ar:=Capped.totalize (mul (const source 2) (quot clock_.computes (const source 131072) (fun _=>by decide)))
abbrev End:=At M0
def half:=indexed source M0
def lookupLit(z:End):Pointer:=⟨z.1,(finProdFinEquiv.symm z.2).1⟩
theorem pointer:Prints half (fun z=>original (lookupLit z)):=by
  have num:=Capped.totalize (quot (copy half).second.computes (const half 2) (fun _=>by decide))
  exact (copy half).first.both num
theorem right_(z:End):right z.1 z.2=(lookupLit z).2:=by
  unfold right wire;exact (places z.1).name.symm_apply_apply _
theorem rightName:Num half (fun z=>(right z.1 z.2).val):=
  (pointer.second).congr (fun z=>congrArg (fun j:Fin (length_ z.1)=>Files.tally j.val) (right_ z).symm)
theorem leftName:Num half (fun z=>(left z.1 z.2).val):=by
  let q:=fun z:End=>(finProdFinEquiv.symm z.2:Fin (length_ z.1)×Fin 2).2.val
  have mode:Num half q:=Capped.totalize (rem_ (copy half).second.computes (const half 2) (fun _=>by decide))
  have var:=pointer.then_ (name.reindex lookupLit)
  have clause:=Capped.totalize (plus ((copy half).first.then_ (n_.reindex Sigma.fst)).computes (pointer.then_ (actualRow.1.reindex lookupLit)).computes)
  apply (NativeDfsLeaf.MaskFile.choose (Capped.totalize (equals mode.computes (const half 0))) var clause).congr
  intro z;let i:Fin 2:=(finProdFinEquiv.symm z.2).2
  let p:=pos (lookupLit z)
  change (if decide (i.val=0) then Files.tally (owner z.1.F p).val else Files.tally (z.1.n+p.1.val))=
    Files.tally (finSumFinEquiv (sideOwner z.1.F (p,finTwoEquiv i))).val
  have publicCase (j:Fin 2):
      (if decide (j.val=0) then Files.tally (owner z.1.F p).val else Files.tally (z.1.n+p.1.val))=
        Files.tally (finSumFinEquiv (sideOwner z.1.F (p,finTwoEquiv j))).val:=by fin_cases j <;>rfl
  exact publicCase i

theorem width_ {X:Type} {s:X→Files.Word} {n:X→ℕ} (h:Num s n):Num s (fun p=>(n p).size):=
  (NativePublicNumbers.logarithm_from s (fun z=>n z+1) (fun _=>Nat.zero_lt_succ _) h.successor).congr (fun p=>congrArg Files.tally (ProbeSlots.size_eq (n p)).symm)
theorem rowBytes:Prints half (fun z=>edgeRow (endpoints (left z.1) (right z.1)) (fun _=>false) (fun _=>false) z.2.val):=by
  have l:=binaryId half (fun z=>(s0 z.1).size) (fun z=>(left z.1 z.2).val)
    ((copy half).first.then_ ((width_ old_size).reindex Sigma.fst)) leftName (fun z=>(left z.1 z.2).isLt.trans_le (Nat.lt_size_self _).le)
  have r:=binaryId half (fun z=>(length_ z.1).size) (fun z=>(right z.1 z.2).val)
    ((copy half).first.then_ ((width_ occurrences).reindex Sigma.fst)) rightName (fun z=>(right z.1 z.2).isLt.trans_le (Nat.lt_size_self _).le)
  apply (l.append (r.append (constant half [false,false]))).congr;intro z
  simp only [edgeRow,edgeIndex,bitAt,dif_pos z.2.isLt,Bool.false_eq_true,if_false,if_true,endpoints]
theorem graphData:Prints source (fun p=>(old p).data):=by
  apply (ChoiceGrid.collect source M0 (fun p i=>edgeRow (endpoints (left p) (right p)) (fun _=>false) (fun _=>false) i.val) wires_ rowBytes).congr
  intro p;change _=(List.range (M0 p)).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];rfl
theorem chooser:Prints source (fun p=>(old p).raw):=by
  let val:=fun p=>NativeGraphMeasure.values (M0 p) (s0 p) (length_ p) (ar p)
  have nums(i:Fin 4):Num source (fun p=>val p i):=by
    fin_cases i
    · exact wires_
    · exact old_size
    · exact occurrences
    · exact dim_
  exact (tuple_written source val nums).both graphData

/-- Under any fixed polynomial declaration bound, the compact ordinary
file itself suffices. No external list of variable names is needed. -/
theorem from_indexed (A d:ℕ):
    let S:={p:Formula//p.n≤A*((CNFPad.raw p).length+1)^d}
    Prints (fun z:S=>CNFPad.raw z.val) (fun z:S=>source z.val):=by
  let S:={p:Formula//p.n≤A*((CNFPad.raw p).length+1)^d}
  let s:S→Files.Word:=fun z=>CNFPad.raw z.val
  let bits:=CNFPad.variables_binary.reindex (Subtype.val:S→Formula)
  have limit:=Capped.totalize (mul (const s A) (timesPower d (copy s).length_.successor.computes))
  have val_(z:S):BinaryIndex.value (field z.val.b z.val.n)=z.val.n:=BinaryIndex.field_val _ _ (by have h:=CNFPad.old_range z.val;omega)
  have num:=CNFPad.bounded_number s _ _ bits limit (fun z=>(val_ z).trans_le z.property)
  exact (num.congr (fun z=>congrArg Files.tally (val_ z))).both (copy s)

end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.chooser
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.from_indexed
