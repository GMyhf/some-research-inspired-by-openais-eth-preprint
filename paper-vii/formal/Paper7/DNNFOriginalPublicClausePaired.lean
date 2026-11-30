import Paper7.DNNFOriginalPublicClauseSortedPrefix
import Paper7.DNNFOriginalPublicClauseWiden
import Paper7.WordMultiTapeCounterPairedFiles

/-! The sorted-directory generator and the clause generator consume
one grammar stream. The first writes on the tree prefix and the second
on the formula suffix, producing the exact concatenated record file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call LocalTables ClauseScan BagScan

def together : Scan.Item→Stmt RecordSource.Sym (43+bankSize+1):=Fold.Product.combine (k:=43) (h:=bankSize) Scan.generate generate
def jointStart (L a w : ℕ) (out : List RecordSource.Sym) : Store RecordSource.Sym (43+bankSize+1):=Fold.Product.bank (k:=43) (h:=bankSize)
  (Scan.bank 0 L a w 0 0 0 []) (bank (treePoint L a w 0 0) []) out
def jointMiddle (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (out : List RecordSource.Sym) : Store RecordSource.Sym (43+bankSize+1):=
  let a:=addressWidth m
  let L:=inputLength s F
  Fold.Product.bank (k:=43) (h:=bankSize) (Scan.bank (extent a s) (afterBag s F w) a w 0 0 0 (Compare.file (directory s F w))) (bank (treePoint L a w (paths s).length (extent a s)) []) out
def jointEnd (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (out : List RecordSource.Sym) : Store RecordSource.Sym (43+bankSize+1):=
  let a:=addressWidth m
  let L:=inputLength s F
  Fold.Product.bank (k:=43) (h:=bankSize) (Scan.bank L (afterBag s F w) a w 0 0 0 (Compare.file (directory s F w))) (bank (idle L a w (paths s).length (2^w) L) (Compare.file (tableRows s F w))) out

def allLocal (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=directory s F w++tableRows s F w
def eachPrice (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=oldPrice s F w+allowance (box (inputLength s F) (addressWidth m) w)

theorem old_out (p l a w f n j : ℕ) (os : List RecordSource.Sym) : (Scan.bank p l a w f n j os).out=os:=rfl
theorem new_out (q : Scalars) (os : List RecordSource.Sym) : (bank q os).out=os:=rfl

theorem joint_head (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    Fold.Bounded together (eachPrice s F w) (jointStart (inputLength s F) (addressWidth m) w [])
      (front (addressWidth m) w s) (jointMiddle s F w (Compare.file (directory s F w))) :=by
  unfold together eachPrice jointStart jointMiddle
  exact Fold.Product.right_file (sorted_head s F w) (head_pass s F w) (old_out ..) (old_out ..) (new_out ..) (new_out ..)

theorem joint_tail (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let p:=Compare.file (directory s F w)
    Fold.Bounded together (eachPrice s F w) (jointMiddle s F w (p++[])) (back F)
      (jointEnd s F w (p++Compare.file (tableRows s F w))) :=by
  unfold together eachPrice jointMiddle jointEnd
  exact Fold.Product.left_file (sorted_tail s F w) (tail_pass s F w) (old_out ..) (old_out ..) (new_out ..) (new_out ..) _

theorem geometry_file (a w : ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) :
    front a w s++back F=Scan.file a w (Geometry.grammar (erased s) (F.map List.length)):=by
  simp only [front,back,Scan.file,Scan.tail,Geometry.grammar,erased_tree,List.map_append,List.append_assoc,List.map_cons]

theorem paired (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    Fold.Bounded together (eachPrice s F w) (jointStart (inputLength s F) (addressWidth m) w [])
      (Scan.file (addressWidth m) w (Geometry.grammar (erased s) (F.map List.length)))
      (jointEnd s F w (Compare.file (allLocal s F w))):=by
  have tail:=joint_tail s F w
  dsimp only at tail
  rw [List.append_nil,←Compare.add_file] at tail
  rw [←geometry_file]
  exact (joint_head s F w).append tail

def bitsOf (s : Shape (Fin m)) (F : CNF (Fin m)):=((sourceCodec (address m)).bits (s,F))
def schedule (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=Raw.seeds 0 (bitsOf s F)++allLocal s F w
def rawPass:=Raw.program together

set_option maxRecDepth 4096 in
theorem raw_generate (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=inputLength s F
    let xs:=bitsOf s F
    ∃u,u≤(a+w+L)*eachPrice s F w+L*(7*a+30) ∧
      Fold.Pass rawPass (Raw.running .tree 0 a (preparedBank a w xs)) (Raw.file a w xs) u
        (Raw.running .done 0 a (jointEnd s F w (Compare.file (schedule s F w)))):=by
  let a:=addressWidth m
  let xs:=bitsOf s F
  let L:=inputLength s F
  let ts:=Geometry.grammar (erased s) (F.map List.length)
  let seed:=Compare.file (Raw.seeds 0 xs)
  obtain ⟨u,hu,work⟩:=paired s F w
  change Fold.Pass together (jointStart L a w []) (Scan.file a w ts) u (jointEnd s F w (Compare.file (allLocal s F w))) at work
  have combined:=work.withPrefix seed
  change Fold.Pass together (jointStart L a w (seed++[])) (Scan.file a w ts) u
    (jointEnd s F w (seed++Compare.file (allLocal s F w))) at combined
  have out : seed++Compare.file (allLocal s F w)=Compare.file (schedule s F w):=(Compare.add_file _ _).symm
  rw [List.append_nil,out] at combined
  have tags : (Raw.data s F).map Raw.tag=ts:=Raw.actual_tags s F
  rw [←tags] at combined
  obtain ⟨v,hv,ran⟩:=Raw.file_time together a w (Raw.data s F) (Raw.legal s F) combined
  have raw : (Raw.data s F).flatMap Raw.original=xs:=Raw.actual s F
  rw [raw] at ran hv
  have limit_ : (Scan.file a w ts).length≤a+w+L:=(show (ts.map (Scan.part a)).sum=L from Raw.size_tags s F) ▸ Scan.byte_limit a w ts
  have step_ : u≤(a+w+L)*eachPrice s F w:=hu.trans (Nat.mul_le_mul_right _ limit_)
  change v≤u+L*(7*a+30) at hv
  exact ⟨v,hv.trans (Nat.add_le_add_right step_ _),ran⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.raw_generate
