import Paper7.NormalBarrierSparseWalshCITapeHeaderTrace

/-! The live escaped body is converted without collecting a channel.
Each source bit becomes a short row and each channel boundary becomes
an empty row, including every empty channel. -/
namespace Paper7.NormalBarrier.SparseWalshCI.HeaderScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def tokens (xs:List Word):=xs.flatMap (fun a=>a.map ByteRows.row++[[]])
theorem letters (F:Word→Word) (n h:ℕ) (row:Word):
    Segments.Runs (prog F) (budget n h) gap gap (Scratch.Map.pairs row) (ByteRows.rows row) := by
  induction row with
  | nil=>exact Segments.nil_ _ _ _ (small n h _ (Nat.zero_le _) (Nat.zero_le _))
  | cons b bs ih=>
    have first:=byte F n h gap bit true [] rfl rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have second:=byte F n h bit gap b [true,b,false] rfl rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by change 3≤budget n h;dsimp only [budget];omega)
    have done_:=Segments.append first (Segments.append second ih)
    exact done_
theorem body (F:Word→Word) (n h:ℕ) (rs:List Word):
    Segments.Runs (prog F) (budget n h) gap gap (Scratch.Map.records rs) (Scratch.Map.records (tokens rs)) := by
  induction rs with
  | nil=>exact Segments.nil_ _ _ _ (small n h _ (Nat.zero_le _) (Nat.zero_le _))
  | cons r rs ih=>
    have ending:=byte F n h gap gap false [false] rfl rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by change 1≤budget n h;dsimp [budget];omega)
    have all_:=Segments.append (letters F n h r) (Segments.append ending ih)
    simpa only [Scratch.Map.records,Scratch.Map.record,ByteRows.rows,tokens,List.flatMap_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
      List.singleton_append,show Scratch.Map.pairs []=[] from rfl,List.nil_append] using all_

theorem volume (rs:List Word):(Scratch.Map.records (tokens rs)).length≤2*(Scratch.Map.records rs).length := by
  induction rs with
  | nil=>simp [tokens,Scratch.Map.records]
  | cons r rs ih=>
    have input:Scratch.Map.records (r::rs)=Scratch.Map.record r++Scratch.Map.records rs:=rfl
    have target:Scratch.Map.records (tokens (r::rs))=ByteRows.rows r++[false]++Scratch.Map.records (tokens rs):=by
      simp [tokens,ByteRows.rows,Scratch.Map.records,Scratch.Map.record,Scratch.Map.pairs,List.append_assoc]
    rw [input,target,List.length_append,List.length_append,ByteFold.size]
    simp only [List.length_singleton,Scratch.Map.record,List.length_append,Scratch.Map.pairs_size];omega

theorem physical (F:Word→Word) (run_:Computes id F):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(src:Word) (rs:List Word),
    let x:=Files.pair src (Scratch.Map.records rs)
    let y:=RecordScan.file (F src) (tokens rs)
    ∃t≤(x.length+1)*(A*(src.length+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word y) t t := by
  obtain ⟨D,o,A,e,go⟩:=ByteFold.physical (prog F) (counter 0) (fun _=>rfl) (local_ F run_)
  obtain ⟨G,g,output⟩:=run_.size_bound
  let B:=fun n:ℕ=>2*(G*(n+1)^g)+1
  let W:=fun n:ℕ=>budget n (B n)
  let fee:=fun n:ℕ=>(B n+3)*(A*(W n+1)^e)
  have poly:PolyBound fee:=by
    dsimp only [fee,W,budget,B];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨D,o,K,k,?_⟩;intro s rs
  let n:=s.length;let out:=Scratch.Map.record (F s);let data:=Scratch.Map.records rs
  let x:=Files.pair s data;let y:=RecordScan.file (F s) (tokens rs);let m:=budget n out.length
  have head_:=header F s
  have tail_:=body F n out.length rs
  have both:=Segments.append head_ tail_
  have src:(Fields.unary s.length++s)++data=x:=by simp [x,Relativized.Counter.Tagged.pairWord,List.append_assoc]
  rw [src] at both
  obtain ⟨exact_,fit⟩:=both
  have end_:TapeFold.result (prog F) (counter 0) x=y:=by
    unfold TapeFold.result;rw [exact_];simp [prog,y,RecordScan.file]
  obtain ⟨t,ct,run⟩:=go m x fit (Nat.zero_le _) (Nat.zero_le _)
  rw [end_] at ct run
  have short:out.length≤B n:=by
    dsimp only [out,Scratch.Map.record,B];rw [List.length_append,Scratch.Map.pairs_size];have a:=output s;change (F s).length≤G*(n+1)^g at a;simp;omega
  have width:m≤W n:=by dsimp only [m,W,budget];omega
  have data_len:data.length≤x.length:=by change data.length≤(Files.pair s data).length;rw [NativeDfsLeaf.Product.pair_size];omega
  have ys:y.length≤B n+2*x.length:=by
    change (out++Scratch.Map.records (tokens rs)).length≤_;rw [List.length_append];have qty:=volume rs;change _≤2*data.length at qty;omega
  have volume_:x.length+y.length+1≤(x.length+1)*(B n+3):=by rw [Nat.add_mul (x.length) 1,one_mul,Nat.mul_add];omega
  refine ⟨t,ct.trans (le_trans ?_ (Nat.mul_le_mul_left (x.length+1) (rate n))),run⟩
  change (x.length+y.length+1)*(A*(m+1)^e)≤(x.length+1)*((B n+3)*(A*(W n+1)^e))
  rw [←Nat.mul_assoc (x.length+1) _ _]
  exact Nat.mul_le_mul volume_ (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _))

end Paper7.NormalBarrier.SparseWalshCI.HeaderScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.HeaderScan.physical

