import Paper7.NormalBarrierSparseWalshCITapeFoldInputTime
import Paper7.NormalBarrierSparseWalshCITapeFixedPrefix

/-! One short-input ordinary program transforms each record to any
finite number of output bytes. A second short program on the first row
may prepend runtime metadata once. The long input has no dummy header. -/
namespace Paper7.NormalBarrier.SparseWalshCI.MapRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform
structure Spec (R:Type) where
  row:R→Word
  header:R→Word
  emit:R→Word
def fold (f:Spec R):TapeFold.Spec Bool R:=⟨fun s=>[s],f.row,fun _=>[],fun _ _=>true,
  fun s r=>if s then f.emit r else f.header r++f.emit r,fun _=>[]⟩
def file (f:Spec R) (rs:List R):=Scratch.Map.records (rs.map f.row)
def result (f:Spec R) (rs:List R):=rs.head?.elim [] f.header++rs.flatMap f.emit
theorem local_ (f:Spec R) (hdr:Computes f.row f.header) (run:Computes f.row f.emit):TapeFold.Ordinary (fold f) := by
  let src:=TapeFold.pair (fold f)
  have all_:Computes src src:=(copy src).computes
  have row_:Computes src (f.row∘Prod.snd):=all_.second
  have body:=row_.then_ (run.reindex Prod.snd);have head_:=row_.then_ (hdr.reindex Prod.snd)
  have output:=Loops.choose (b:=fun x:Bool×R=>x.1) all_.first body (head_.append body)
  exact ⟨(constant _ []).computes,(constant src [true]).computes,output,(constant _ []).computes⟩

theorem rest (f:Spec R) (rs:List R):(TapeFold.process (fold f) true rs).2=rs.flatMap f.emit := by
  induction rs with
  | nil=>rfl
  | cons a rs ih=>change f.emit a++(TapeFold.process (fold f) true rs).2=_;rw [ih];rfl
theorem out (f:Spec R) (rs:List R):TapeFold.result (fold f) false rs=result f rs := by
  cases rs with
  | nil=>rfl
  | cons r rs=>
    change []++(((f.header r++f.emit r)++(TapeFold.process (fold f) true rs).2)++[])=_
    rw [rest];simp [result,List.append_assoc]

theorem physical (f:Spec R) (hdr:Computes f.row f.header) (work:Computes f.row f.emit):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (rs:List R),(∀r∈rs,(f.row r).length≤M)→
      ∃t≤((file f rs).length+1)*(A*(M+1)^e),FileCall.Returns D o (Fields.word (file f rs)) (Fields.word (result f rs)) t t := by
  let fixed:=Scratch.Map.record [false]
  obtain ⟨D,o,H,prefix_⟩:=FixedPrefix.run fixed
  obtain ⟨V,j,A,e,each⟩:=TapeFold.input_time (fold f) (local_ f hdr work)
  obtain ⟨B,b,oh⟩:=hdr.size_bound
  obtain ⟨C,c,ow⟩:=work.size_bound
  let fit:=fun n:ℕ=>1+n+B*(n+1)^b+C*(n+1)^c
  have poly:PolyBound (fun n=>H+1+4*(A*(fit n+1)^e)):=by
    dsimp only [fit];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨call D o V,slot o j,K,k,?_⟩;intro M rs small
  have localSize (s:Bool) (xs:List R) (bounds:∀r∈xs,(f.row r).length≤M):TapeFold.sizes (fold f) (fit M) s xs:=by
    induction xs generalizing s with
    | nil=>change 1≤fit M;dsimp [fit];omega
    | cons r rs ih=>
      have cap:=bounds r (by simp)
      have h: (f.header r).length≤B*(M+1)^b:=(oh r).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) _))
      have u: (f.emit r).length≤C*(M+1)^c:=(ow r).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _))
      refine ⟨by change 1≤fit M;dsimp [fit];omega,by change (f.row r).length≤fit M;dsimp [fit];omega,?_,ih true (fun q h=>bounds q (List.mem_cons_of_mem _ h))⟩
      cases s <;>simp only [fold,Bool.false_eq_true,if_false,if_true,List.length_append,fit] <;>omega
  obtain ⟨t,ct,st⟩:=prefix_ (file f rs)
  obtain ⟨u,cu,su⟩:=each (fit M) false rs (localSize false rs small) (Nat.zero_le _) (Nat.zero_le _)
  have same:fixed++file f rs=TapeFold.file (fold f) false rs:=rfl
  rw [same] at st;rw [out] at su
  obtain ⟨z,cz,sz⟩:=FileCall.executed D o V j _ _ _ _ _ _ _ st su
  let n:=(file f rs).length+1
  have size: (TapeFold.file (fold f) false rs).length+1≤n*4:=by rw [←same,List.length_append];change 3+_+1≤(_+1)*4;omega
  have price:=cu.trans (Nat.mul_le_mul_right (A*(fit M+1)^e) size)
  rw [Nat.mul_assoc] at price
  change t≤n*H at ct
  refine ⟨z,le_trans ?_ (Nat.mul_le_mul_left n (rate M)),TapeSort.clock sz⟩
  change z≤n*(H+1+4*(A*(fit M+1)^e))
  rw [Nat.mul_add n _ (4*_ ),Nat.mul_add n H 1,Nat.mul_one]
  have pos:0<n:=Nat.succ_pos _;omega

end Paper7.NormalBarrier.SparseWalshCI.MapRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MapRows.physical

