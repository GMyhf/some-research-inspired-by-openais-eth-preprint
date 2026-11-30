import Paper7.DNNFOriginalPublicRawWrite

/-! One complete first pass reads every width and original bit, counts
the file and physically emits its initialization rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

theorem capture_digits (a n : ℕ) :
    Fold.Pass capture (running .tree 0 a (Scan.bank 0 0 a 0 0 0 0 [])) (List.replicate n .digit) (3*n)
      (running .tree 0 (a+n) (Scan.bank 0 0 (a+n) 0 0 0 0 [])):=by
  induction n generalizing a with
  | zero=>simpa using Fold.Pass.nil (code:=capture) (running .tree 0 a (Scan.bank 0 0 a 0 0 0 0 []))
  | succ n ih=>
    simpa only [List.replicate_succ,Nat.mul_succ,show a+1+n=a+(n+1) from by omega,show 2+1+3*n=3*n+3 from by omega] using
      Fold.Pass.cons (digit_step a) (ih (a+1))

theorem capture_slots (a w n : ℕ) :
    Fold.Pass capture (running .tree 0 a (Scan.bank 0 0 a w 0 0 0 [])) (List.replicate n .slot) (2*n)
      (running .tree 0 a (Scan.bank 0 0 a (w+n) 0 0 0 [])):=by
  induction n generalizing w with
  | zero=>simpa using Fold.Pass.nil (code:=capture) (running .tree 0 a (Scan.bank 0 0 a w 0 0 0 []))
  | succ n ih=>
    simpa only [List.replicate_succ,Nat.mul_succ,show w+1+n=w+(n+1) from by omega,show 1+1+2*n=2*n+2 from by omega] using
      Fold.Pass.cons (slot_step a w) (ih (w+1))

theorem capture_bits (a w base : ℕ) (xs : List Bool) (out : List RecordSource.Sym) :
    ∃u,u≤xs.length*(10*(base+xs.length)+18) ∧
      Fold.Pass capture (running .tree 0 a (Scan.bank 0 base a w 0 0 0 out)) (xs.map .bit) u
        (running .tree 0 a (Scan.bank 0 (base+xs.length) a w 0 0 0 (out++Compare.file (seeds base xs)))):=by
  induction xs generalizing base out with
  | nil=>exact ⟨0,Nat.zero_le _,by simp [seeds,Compare.file,RecordSource.file];exact .nil _⟩
  | cons b bs ih=>
    let os:=out++Compare.file [Flat.constantRow base b]
    have first_ : Does (capture (.bit b)) (running .tree 0 a (Scan.bank 0 base a w 0 0 0 out)) (10*base+17)
        (running .tree 0 a (Scan.bank 0 (base+1) a w 0 0 0 os)):=local_run _ (write_record a w base b out)
    obtain ⟨v,hv,rest⟩:=ih (base+1) os
    have e : base+1+bs.length=base+(bs.length+1):=by omega
    have tail : os++Compare.file (seeds (base+1) bs)=out++Compare.file (seeds base (b::bs)):=by
      change (out++Compare.file [_])++Compare.file _=out++Compare.file ([_]++_)
      rw [Compare.add_file,List.append_assoc]
    rw [e,tail] at rest
    rw [e] at hv
    refine ⟨_,?_,Fold.Pass.cons first_ rest⟩
    rw [List.length_cons,Nat.succ_mul bs.length];omega

theorem capture_all (a w : ℕ) (xs : List Bool) :
    ∃u,u≤3*a+2*w+xs.length*(10*xs.length+18) ∧
      Fold.Pass capture (Fold.Replay.zero RecordSource.Sym 48) (file a w xs) u
        (running .tree 0 a (Scan.bank 0 xs.length a w 0 0 0 (Compare.file (seeds 0 xs)))):=by
  have start : running .tree 0 0 (Scan.bank 0 0 0 0 0 0 0 [])=Fold.Replay.zero RecordSource.Sym 48:=by
    rw [←Scan.zero]
    have em : params Mode.tree.index 0 0=fun _=>0:=by funext i;fin_cases i <;> rfl
    unfold running;rw [em];exact all_zero 4 43 []
  have d:=capture_digits 0 a
  have h:=capture_slots a 0 w
  obtain ⟨u,hu,b⟩:=capture_bits a w 0 xs []
  simp only [Nat.zero_add,List.nil_append] at d h hu b
  rw [start] at d
  exact ⟨3*a+2*w+u,by omega,(d.join h).join b⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.capture_all
