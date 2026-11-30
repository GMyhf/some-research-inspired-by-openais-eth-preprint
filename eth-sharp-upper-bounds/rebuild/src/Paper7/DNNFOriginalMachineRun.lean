import Paper7.DNNFOriginalMachineFields
import Paper7.WordMultiTapePrinted
import Paper7.DNNFOriginalPhysicalGrowth

/-! Run the entire physical normalization, d-DNNF generation, projection
and variable-length serialization on one fixed machine with the original
canonical file in its initial data cells. Only the topology/length schedule
is preloaded, and the execution price includes every addressed head visit. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation DefinitionalCNF BitRows
open WordSimulation.MultiTape

theorem slots_count (c p : Block I (Bank a w)) (q : RecordPlan I a w) (t : ℕ) (h : t≤w) :
    (slotsPlan c p q t h).layout.count=q.layout.count+t := by
  induction t with
  | zero=>rfl
  | succ t ih=>change (slotsPlan c p q t _).layout.count+1=_;rw [ih (by omega)];omega

theorem bridge_count (c p : Block I (Bank a w)) (q : RecordPlan I a w) :
    (bridgePlan c p q).layout.count=q.layout.count+w+1 := by
  change (slotsPlan c p q w le_rfl).layout.count+1=_
  rw [slots_count]

theorem sites_count (s : Shape V) (f : Site s→SiteData I a w) :
    (fromSites s f).layout.count+w+2=leaves s*(w+3) := by
  induction s with
  | bag b=>simp [fromSites,RecordPlan.layout,Layout.count,leaves];omega
  | attach l r hl hr=>
    change (fromSites l _).layout.count+(bridgePlan _ _ (fromSites r _)).layout.count+1+w+2=(leaves l+leaves r)*(w+3)
    rw [bridge_count,Nat.add_mul]
    have lfit:=hl (fun i=>f (.inl i))
    have rfit:=hr (fun i=>f (.inr i))
    omega

def plan (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) :=
  let tree:=fixedShape (addressWidth (m+n)) s
  originalPlan tree (rawSite w tree (formulaPins _ F))

theorem count (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) :
    (plan m n w s F).layout.count=leaves s*(w+3)-1 := by
  unfold plan originalPlan
  rw [bridge_count]
  have h:=sites_count (fixedShape (addressWidth (m+n)) s) (rawSite w _ (formulaPins _ F))
  have leavesEq : leaves (fixedShape (addressWidth (m+n)) s)=leaves s:=shapePins_leaves _ _
  rw [leavesEq] at h
  omega

def circuit (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :=
  let P:=plan m n w s F
  withConstants (Block.seq P.compile (compiler m n P.layout.count w prune))

def outputPorts (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) :=
  descriptors (addressWidth m) ((plan m n w s F).layout.count*2^w*5)

def code (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :=
  let xs:=cells s F (addressWidth (m+n))
  Flat.masked (circuit m n w s F prune) (port xs) (xs.length+1) (outputPorts m n w s F)

def simulate (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :=
  let op:=code m n w s F prune
  let file:=(sourceCodec (address (m+n))).bits (s,F)
  run Guarded.machine (Guarded.config (Guarded.tape op) (Interpreter.fresh (input file))) op.length

theorem bit_output (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :
    Flat.Printed (code m n w s F prune) (input ((sourceCodec (address (m+n))).bits (s,F)))
      (parsedRun m n w prune s F).1 := by
  let xs:=cells s F (addressWidth (m+n))
  let v:=sourcePins s F
  let P:=plan m n w s F
  let g:=P.layout.count*2^w*5
  let base:=Block.seq P.compile (compiler m n P.layout.count w prune)
  let C:=circuit m n w s F prune
  let ports:=outputPorts m n w s F
  apply Flat.print_as C (port xs) (xs.length+1) (port_fits xs) ports _ v
  · exact funext (original_port s F)
  · change Flat.outputBits (descriptors _ g) ((withConstants base).run v)=_
    rw [withConstants_value]
    change emit ((descriptors (addressWidth m) g).map (Prod.map (Sum.elim id (base.run v)) (Sum.elim id (base.run v)))) []=_
    rw [descriptors_value]
    rfl

def price (L G H : ℕ) := (G+(H+H))*(6*(L+1+G+(H+H))+3)+H*(4*(L+1+G+(H+H))+2)

theorem execution_cost {V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ} (e : V≃Fin m) (f : W≃Fin n)
    (w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool)
    (conn : s.asTree.connected) (cover : s.asTree.primal F) (hw : s.asTree.bounded w) :
    let file:=(sourceCodec (address (m+n))).bits (s,F)
    let g:=(leaves s*(w+3)-1)*2^w*5
    let H:=bitsBound g (addressWidth m)
    (code m n w s F prune).length≤price file.length (2+frontPrice m n w s F prune) H := by
  let P:=plan m n w s F
  let Gout:=P.layout.count*2^w*5
  let xs:=cells s F (addressWidth (m+n))
  let C:=circuit m n w s F prune
  let ps:=outputPorts m n w s F
  have steps:=Flat.masked_cost C (port xs) (xs.length+1) (port_fits xs) ps
  have l : xs.length=((sourceCodec (address (m+n))).bits (s,F)).length := by
    simpa [view,xs] using congrArg List.length (actual_file s F)
  obtain ⟨_,_,_,work,_⟩:=parsed_correct e f w prune s F conn cover hw
  change P.compile.gates+(compiler m n P.layout.count w prune).gates+_≤frontPrice m n w s F prune at work
  have gc : C.gates≤2+frontPrice m n w s F prune := by
    change (withConstants (Block.seq _ _)).gates≤_
    rw [withConstants_cost]
    change 2+(P.compile.gates+(compiler m n P.layout.count w prune).gates)≤_
    omega
  have H:=descriptors_length (addressWidth m) Gout
  change ps.length≤bitsBound (P.layout.count*2^w*5) (addressWidth m) at H
  have hb:=H.trans_eq (congrArg (fun z=>bitsBound (z*2^w*5) (addressWidth m)) (count m n w s F))
  dsimp only at steps ⊢
  exact steps.trans (by rw [l];unfold price;gcongr)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.bit_output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.execution_cost
