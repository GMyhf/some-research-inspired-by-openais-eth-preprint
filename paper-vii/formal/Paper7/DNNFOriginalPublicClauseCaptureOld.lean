import Paper7.DNNFOriginalPublicRawBagFile
import Paper7.WordMultiTapeCounterSilentProduct

/-! The original seed printer is retained verbatim inside the combined
measurement pass. It emits the actual bit at each successive raw cell. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def oldMeasure : Raw.Input→Stmt RecordSource.Sym 43
  | .digit=>Scan.measure .digit | .slot=>Scan.measure .slot | .bit b=>Scan.outer (Raw.writeBit b)

theorem repeat_code {f : X→Stmt Z k} {g : Y→Stmt Z k} {x : X} {y : Y} (eq : f x=g y)
    {s t : Store Z k} {u n : ℕ} (run_ : Fold.Pass f s (List.replicate n x) u t) :
    Fold.Pass g s (List.replicate n y) u t:=by
  induction n generalizing s u with
  | zero=>cases run_;exact .nil _
  | succ n ih=>rw [List.replicate_succ] at run_ ⊢;cases run_ with | cons h tail=>exact .cons (eq ▸ h) (ih tail)

theorem seed_bits (a w base : ℕ) (xs : List Bool) (out : List RecordSource.Sym) :
    ∃u,u≤xs.length*(10*(base+xs.length)+18) ∧
      Fold.Pass oldMeasure (Scan.bank 0 base a w 0 0 0 out) (xs.map .bit) u
        (Scan.bank 0 (base+xs.length) a w 0 0 0 (out++Compare.file (Raw.seeds base xs))):=by
  induction xs generalizing base out with
  | nil=>exact ⟨0,Nat.zero_le _,by simp [Raw.seeds,Compare.file,RecordSource.file];exact .nil _⟩
  | cons b bs ih=>
    let os:=out++Compare.file [Flat.constantRow base b]
    have first_ : Does (oldMeasure (.bit b)) (Scan.bank 0 base a w 0 0 0 out) (10*base+17)
        (Scan.bank 0 (base+1) a w 0 0 0 os):=Raw.write_record a w base b out
    obtain ⟨v,hv,rest⟩:=ih (base+1) os
    have e : base+1+bs.length=base+(bs.length+1):=by omega
    have tail : os++Compare.file (Raw.seeds (base+1) bs)=out++Compare.file (Raw.seeds base (b::bs)):=by
      change (out++Compare.file [_])++Compare.file _=out++Compare.file ([_]++_)
      rw [Compare.add_file,List.append_assoc]
    rw [e,tail] at rest
    rw [e] at hv
    refine ⟨_,?_,Fold.Pass.cons first_ rest⟩
    rw [List.length_cons,Nat.succ_mul bs.length];omega

theorem old_capture (a w : ℕ) (xs : List Bool) :
    ∃u,u≤2*a+2*w+xs.length*(10*xs.length+18) ∧
      Fold.Pass oldMeasure (Fold.Replay.zero RecordSource.Sym 43) (Raw.file a w xs) u
        (Scan.bank 0 xs.length a w 0 0 0 (Compare.file (Raw.seeds 0 xs))):=by
  have digits:=repeat_code (g:=oldMeasure) (y:=Raw.Input.digit) (by rfl) (Scan.digits 0 a)
  have slots:=repeat_code (g:=oldMeasure) (y:=Raw.Input.slot) (by rfl) (Scan.slots a 0 w)
  obtain ⟨u,hu,bits⟩:=seed_bits a w 0 xs []
  simp only [Nat.zero_add,List.nil_append] at digits slots bits hu
  rw [Scan.zero]
  exact ⟨_,by omega,(digits.join slots).join bits⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.old_capture
