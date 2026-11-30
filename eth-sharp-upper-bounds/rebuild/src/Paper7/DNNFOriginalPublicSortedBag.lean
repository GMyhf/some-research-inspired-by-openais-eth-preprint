import Paper7.DNNFOriginalPublicBagHardware
import Paper7.DNNFOriginalPublicBagFields

/-! On the original tree and CNF file, every named bag produces the
entire canonical listing of its distinct variables on a single fixed
ordinary machine. Its field position uses erased lengths only. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer

theorem extent_erased (a : ℕ) (s : Shape V) : extent a (erased s)=extent a s:=by
  induction s with
  | bag b=>simp [erased,renameShape,extent]
  | attach l r lh rh=>change 2+extent a (erased l)+extent a (erased r)=_;rw [lh,rh];rfl

theorem start_erased (a : ℕ) (s : Shape V) (p : List Bool) : start a (erased s) p=start a s p:=by
  induction s generalizing p with
  | bag b=>cases p <;> rfl
  | attach l r lh rh=>
    cases p with
    | nil=>rfl
    | cons d rest=>cases d with
      | false=>exact congrArg (2+·) (lh rest)
      | true=>change 2+extent a (erased l)+start a (erased r) rest=2+extent a l+start a r rest;rw [extent_erased,rh]

theorem past (xs : Tape) (z : ℕ) (bound : xs.length≤z) : input xs z=false:=by
  simp [input,Flat.external,Nat.not_lt.mpr bound]

theorem sorted_original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (path : List Bool) (b : List (Fin m)) (hit : bagAt s path=some b) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let L:=src.length
    let x:=start a (erased s) path
    let names:=(Coordinates.listing (Equiv.refl (Fin m)) b.toFinset).values
    ∃u,u≤BagScan.Hardware.runtime L a w b.length ∧
      let R:=MultiTape.run BagScan.Hardware.machine (BagScan.Hardware.initial_ x L a w b.length (input src)) u
      (∀i : Fin w,∀p : Port a,R.tape 36 (BagScan.spot (BagScan.location L a i.val) p) 0=
        bankPins (Equiv.refl (Fin m)) names (i,p)) ∧
        BagScan.Hardware.machine.table.get (MultiTape.code (MultiTape.read R))=none := by
  let a:=addressWidth m
  let src:=(sourceCodec (address m)).bits (s,F)
  let L:=src.length
  let x:=start a s path
  let C:=BagScan.location L a w
  let T:=BagScan.Hardware.arena L a w
  let rs:=BagScan.sortRows L C T a w b.length x
  have room : C+a+1≤T:=by simp [C,T,BagScan.Hardware.arena,BagScan.location,Nat.succ_mul,Nat.add_assoc]
  obtain ⟨fields,bits⟩:=original s F path b hit
  obtain ⟨positive,mark⟩:=first_token s F
  have blank (i : Fin w) (p : Port a) : BagScan.word (input src) (BagScan.location L a i.val) p=false:=past src _ (BagScan.span L a w i p).1
  have sorted:=BagScan.sorted (input src) L C T a w b.length x le_rfl room fields positive mark blank
  have source : BagScan.raw (input src) x a b.length=rawPins (Equiv.refl (Fin m)) b.get:=bits
  rw [source,sparse_coordinates] at sorted
  obtain ⟨u,hu,mem,halt⟩:=BagScan.Hardware.executed (input src) x L a w b.length fields
  dsimp only
  rw [start_erased]
  exact ⟨u,hu,fun i p=>(mem _).trans (sorted i p),halt⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.sorted_original
