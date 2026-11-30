import Paper7.DNNFOriginalSourcePins
import Paper7.DNNFOriginalReadSource

/-! A paid original-file reader followed by the full physical record
generator. The source port numbers refer only to positions in the original
tree and signed literal lists; public and witness names occupy adjacent
numeric intervals. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinarySource OrdinaryFile OrdinaryFile.Writer OrdinaryScan BitRows BitStream WordSimulation DefinitionalCNF
variable {V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ}

def parsedRun (m n w : ℕ) (prune : Bool) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) :=
  rawRun m n w prune (fixedShape (addressWidth (m+n)) s) (formulaPins (addressWidth (m+n)) F) (sourcePins s F)

def fileRun (m n w : ℕ) (prune : Bool) (input : Tape) : ReadBits.Result Tape :=
  (ReadBits.source (m+n) input).bind (fun ((s,F),rest)=>
    if rest.isEmpty then
      let out := parsedRun m n w prune s F
      ⟨some out.1,out.2+1⟩
    else ⟨none,1⟩)

theorem formulaPins_literals (a : ℕ) (F : CNF α) : literals (formulaPins a F)=literals F := by
  unfold literals formulaPins
  have eq : (List.ofFn (fun r : Fin F.length=>List.ofFn (fun k : Fin (F.get r).length =>
      Signed.mk (SourcePin.literal (a := a) r k) (.polarity r k)))).map List.length=F.map List.length := by
    apply List.ext_getElem
    · simp
    · intro r h₁ h₂
      simp
  rw [eq]

omit [DecidableEq V] in
theorem lift_numeric {p : ℕ} (e : V≃Fin p) (z : V→Bool) :
    liftValues e z ∘ wordOfFin = z ∘ e.symm := by
  funext x
  have h : wordOfFin x=repr e (e.symm x) := by
    apply BitVec.eq_of_toNat_eq
    simp [wordOfFin,repr_nat]
  simp [h,liftValues]

def frontPrice (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :=
  let N := leaves s*(w+3)-1
  rawPrice (addressWidth (m+n)) w (occurrences s).length (height s) F.length (literals F) N +
    suffixPrice m n N w prune

theorem parsed_correct (e : V≃Fin m) (f : W≃Fin n) (w : ℕ) (prune : Bool) (s : Shape (Fin (m+n)))
    (F : CNF (Fin (m+n))) (conn : s.asTree.connected) (cover : s.asTree.primal F) (hw : s.asTree.bounded w) :
    let g := (leaves s*(w+3)-1)*2^w*5
    let out := parsedRun m n w prune s F
    ∃ D : DAG (V ⊕ W) g,
      (file ((address m).via e)).parse out.1=some (⟨g,selected prune D⟩,[]) ∧
      out.1.length ≤ bitsBound g (addressWidth m) ∧ out.2 ≤ frontPrice m n w s F prune ∧
      D.Decomp ∧ D.Deterministic ∧ ∀ z,D.sem z D.root ↔ Holds F (z ∘ (joined e f).symm) := by
  let a := addressWidth (m+n)
  let S := fixedShape a s
  let v := sourcePins s F
  let C := formulaPins a F
  have tree : actualTree v S=(renameShape wordOfFin s).asTree := sourceBag_value s F
  have formulaEq : C.map (List.map (actual v))=rename wordOfFin F := sourceFormula_value s F
  have inj : Function.Injective (@wordOfFin (m+n)) := repr_injective (Equiv.refl _)
  have con : (actualTree v S).connected := tree ▸ rename_connected _ inj s conn
  have pr : (actualTree v S).primal (C.map (List.map (actual v))) := by rw [tree,formulaEq]; exact rename_primal _ _ _ cover
  have wi : (actualTree v S).bounded w := tree ▸ (rename_width _ inj s w).mpr hw
  have raw := raw_output e f v w prune S C (source_fit s F) con pr wi
  dsimp only at raw ⊢
  have t : leaves S=leaves s := shapePins_leaves _ _
  have h : height S=height s := shapePins_height _ _
  have q : (occurrences S).length=(occurrences s).length := shapePins_occurrences _ _
  have k : literals C=literals F := formulaPins_literals .. 
  have c : C.length=F.length := List.length_ofFn
  rw [t,h,q,k,c] at raw
  obtain ⟨D,fmt,sz,work,dec,det,truth⟩ := raw
  refine ⟨D,fmt,sz,work,dec,det,fun z=>?_⟩
  rw [truth,formulaEq,holds_rename,lift_numeric]

theorem file_projection (e : V≃Fin m) (f : W≃Fin n) (w : ℕ) (prune : Bool) (s : Shape (Fin (m+n)))
    (F : CNF (Fin (m+n))) (conn : s.asTree.connected) (cover : s.asTree.primal F) (hw : s.asTree.bounded w)
    (unique : prune=true→∀ (x : V→Bool) (y z : W→Bool),
      Holds F (Sum.elim x y ∘ (joined e f).symm)→Holds F (Sum.elim x z ∘ (joined e f).symm)→y=z) :
    let g := (leaves s*(w+3)-1)*2^w*5
    let input := (sourceCodec (address (m+n))).bits (s,F)
    let run := fileRun m n w prune input
    ∃ (out : Tape) (D : DAG V g),run.out=some out ∧
      (file ((address m).via e)).parse out=some (⟨g,D⟩,[]) ∧ out.length≤bitsBound g (addressWidth m) ∧
      run.work≤22*input.length+3+frontPrice m n w s F prune ∧
      D.Decomp ∧ (prune=true→D.Deterministic) ∧
      ∀ x,D.sem x D.root ↔ ∃ y : W→Bool,Holds F (Sum.elim x y ∘ (joined e f).symm) := by
  let input := (sourceCodec (address (m+n))).bits (s,F)
  obtain ⟨rd,rw_⟩ := ReadBits.source_put (m+n) s F []
  change (ReadBits.source (m+n) input).out=some ((s,F),[]) at rd
  have len : input.length=(sourceCodec (address (m+n))).size (s,F) := by simpa only [List.length_nil,Nat.add_zero] using (sourceCodec (address (m+n))).length_put (s,F) []
  change (ReadBits.source (m+n) input).work≤2*input.length+20*(sourceCodec (address (m+n))).size (s,F)+2 at rw_
  rw [←len] at rw_
  obtain ⟨D,fmt,sz,price,dec,det,truth⟩ := parsed_correct e f w prune s F conn cover hw
  let out := parsedRun m n w prune s F
  refine ⟨out.1,selected prune D,?_,fmt,sz,?_,?_⟩
  · change (fileRun m n w prune input).out=some _
    simp [fileRun,ReadBits.Result.bind,rd,out]
  · change (fileRun m n w prune input).work≤22*input.length+3+frontPrice m n w s F prune
    simp only [fileRun,ReadBits.Result.bind,rd,List.isEmpty_nil,if_true]
    change out.2≤frontPrice m n w s F prune at price
    change _+(out.2+1)≤_
    omega
  · cases prune with
    | false =>
      refine ⟨D.project_decomp dec,by simp,fun x=>(D.project_sem dec _ x).trans (exists_congr fun y=>truth (Sum.elim x y))⟩
    | true =>
      have uniq : UniqueWitness D := fun x y z hy hz=>unique rfl x y z ((truth _).mp hy) ((truth _).mp hz)
      obtain ⟨pd,dt,eq⟩ := projected_correct D dec det uniq
      exact ⟨pd,fun _=>dt,fun x=>(eq x).trans (exists_congr fun y=>truth (Sum.elim x y))⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.parsed_correct
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.file_projection
