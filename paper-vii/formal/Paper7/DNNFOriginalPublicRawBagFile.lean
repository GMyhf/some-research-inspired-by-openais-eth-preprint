import Paper7.DNNFOriginalPublicRawScanBound

/-! A single width-prefixed original file is the complete initial
input. There is no second copy of its bits or its erased geometry. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan
open OrdinarySource DefinitionalCNF BitStream OrdinaryFile.Writer

def generate:=program Scan.generate
def machine:=Fold.Replay.evaluator (bits capture) (bits generate) alphabet capture generate
def initial_ (xs : List Input):=Fold.Replay.source (bits capture) (bits generate) 48 alphabet xs (fun _=>false)

theorem evaluated {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let xs:=(sourceCodec (address m)).bits (s,F)
    let es:=entries a 0 (erased s)
    ∃u,u≤time xs.length a w ∧ let R:=run machine (initial_ (file a w xs)) u
      (∀z,R.tape 52 z 0=Interpreter.rows 0 (input xs) (allRows xs.length a w es) z) ∧ machine.table.get (MultiTape.code (read R))=none :=by
  let a:=addressWidth m
  let xs:=(sourceCodec (address m)).bits (s,F)
  let es:=entries a 0 (erased s)
  let ts:=Geometry.grammar (erased s) (F.map List.length)
  let L:=xs.length
  let B:=Scan.cap L a w
  let rs:=allRows L a w es
  let prefix_:=Compare.file (seeds 0 xs)
  have eq : (ts.map (Scan.part a)).sum=L:=size_tags s F
  obtain ⟨f,hf,first_⟩:=capture_all a w xs
  obtain ⟨n,hn,scan⟩:=Scan.second_pass (erased s) (F.map List.length) a w
  change Fold.Pass Scan.generate (Scan.bank 0 ((ts.map (Scan.part a)).sum) a w 0 0 0 []) (Scan.file a w ts) n
    (Scan.bank ((ts.map (Scan.part a)).sum) (after ((ts.map (Scan.part a)).sum) a w es.length) a w 0 0 0
      (Compare.file (allRows ((ts.map (Scan.part a)).sum) a w es))) at scan
  rw [eq] at scan
  have tags : (data s F).map tag=ts:=actual_tags s F
  rw [←tags] at scan
  have full:=scan.withPrefix prefix_
  change Fold.Pass Scan.generate (Scan.bank 0 L a w 0 0 0 (prefix_++[])) _ n (Scan.bank L (after L a w es.length) a w 0 0 0 (prefix_++Compare.file rs)) at full
  rw [List.append_nil] at full
  obtain ⟨h,hh,next_⟩:=file_time Scan.generate a w (data s F) (legal s F) full
  have raw : (data s F).flatMap original=xs:=actual s F
  rw [raw] at hh next_
  have printed : prefix_++Compare.file rs=Compare.file (seeds 0 xs++rs):=(Compare.add_file _ _).symm
  obtain ⟨v,hv,mem,stop⟩:=Fold.Replay.row_run (bits capture) (bits generate) alphabet capture generate (fit capture) (fit generate)
    (file a w xs) (fun _=>false) (seeds 0 xs++rs) first_ next_ printed
  change ∀z,(run machine (initial_ (file a w xs)) v).tape 52 z 0=Interpreter.rows 0 (fun _=>false) (seeds 0 xs++rs) z at mem
  rw [Flat.rows_append,seed_input] at mem
  have count : (Scan.file a w ts).length≤a+w+L:=eq ▸ Scan.byte_limit a w ts
  change n≤(Scan.file a w ts).length*Scan.budget (Scan.cap ((ts.map (Scan.part a)).sum) a w) at hn
  rw [eq] at hn
  have stage:=hn.trans (Nat.mul_le_mul_right _ count)
  have encoded : (file a w xs).length=a+w+L:=by simp [file,L,Nat.add_assoc]
  have fresh:=Flat.line_fee (seeds 0 xs) L (by simpa only [Nat.zero_add] using seeds_inside 0 xs)
  rw [seeds_length] at fresh
  have sorted_ : (Interpreter.lines rs).length≤L*Scan.factor a w*(6*B+3):=all_fee s F w
  have bytes : (Interpreter.lines (seeds 0 xs++rs)).length=(Interpreter.lines (seeds 0 xs)).length+(Interpreter.lines rs).length:=by simp [Interpreter.lines]
  rw [bytes,encoded] at hv
  change f≤3*a+2*w+L*(10*L+18) at hf
  change h≤n+L*(7*a+30) at hh
  change (Interpreter.lines (seeds 0 xs)).length≤L*(6*L+3) at fresh
  change n≤(a+w+L)*Scan.budget B at stage
  have second_ : h≤(a+w+L)*Scan.budget B+L*(7*a+30):=hh.trans (Nat.add_le_add_right stage _)
  have rows_:=Nat.mul_le_mul_left 8 (Nat.add_le_add fresh sorted_)
  have total:=Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hf (a+w+L)) second_) rows_) 19
  have vbound:=hv.trans total
  refine ⟨v,?_,mem,stop⟩
  apply vbound.trans
  change _≤2*a+2*w+L*(7*a+6)+(a+w+L)+(a+w+L)*Scan.budget B+8*(L*Scan.factor a w*(6*B+3))+19+
    (3*a+2*w+L*(10*L+18)+L*(7*a+30)+8*(L*(6*L+3)))
  omega

theorem original_banks {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let xs:=(sourceCodec (address m)).bits (s,F)
    let es:=entries a 0 (erased s)
    ∃u,u≤10^20*(xs.length+a+w+1)^16 ∧ let R:=run machine (initial_ (file a w xs)) u
      (∀path b,bagAt s path=some b→∃i,i<es.length ∧ ∀j : Fin w,∀p : Port a,
        R.tape 52 (spot (location (after xs.length a w i) a j.val) p) 0=
          bankPins (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) b.toFinset).values (j,p)) ∧
      machine.table.get (MultiTape.code (read R))=none :=by
  obtain ⟨u,hu,mem,stop⟩:=evaluated s F w
  refine ⟨u,hu.trans (closed_time ..),?_,stop⟩
  intro path b hit
  obtain ⟨i,hi,real⟩:=original_observation s F w path b hit
  exact ⟨i,hi,fun j p=>(mem _).trans (real j p)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.original_banks
