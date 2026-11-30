import Paper7.NormalBarrierSparseCountRequest
import Paper7.NormalBarrierSparseCountSource
import Paper7.NormalBarrierSparseLearnOriginal

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open CircuitEncoding SparseLearner LowWeight LowWeight.Physical NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
open CapacityPatternsFinite (volume)

theorem original:∃M:Decider,∃o:Fin M.k,∃K e A₂ e₂:ℕ,∀{w} (C:Circuit (Fin w)) (t:ℕ),
    (sourceTerms C).card≤t →
    let P:=K*(w+(Code.write C).length+t+1)^e;let s:=(sourceTerms C).card;let k:=min w (Nat.log 2 t)
    ∃u≤volume w k*P+2^s*(A₂*(w+s+1)^e₂),FileCall.Returns M o (Fields.word (SparseBudget.source C t))
      (Fields.word (BitStream.low (w+1) (assignments C) [])) u P:=by
  obtain ⟨D,a,A,i,prep⟩:=Loader.setup
  obtain ⟨Q,b,B,j,learn⟩:=all_input
  obtain ⟨R,c,G,l,pack⟩:=callback (copy originalPage) requested Q b
  obtain ⟨U,d,F,h,run_⟩:=ordinary
  obtain ⟨H,g,outsize⟩:=after_size
  let big:=fun n:ℕ=>128*(8*(n+2))^2
  let L:=fun n:ℕ=>A*(n+1)^i+1+G*(2*big n+1)^l+B*(8*(n+2))^j+1
  let J:=fun n:ℕ=>F*(H*(3*big n+2)^g+1)^h
  let fee:=fun n=>L n+J n
  have poly:PolyBound fee:=(PolyBound.add (PolyBound.add (PolyBound.add (PolyBound.add (PolyBound.add (PolyBound.mul (PolyBound.constant A) (PolyBound.pow (PolyBound.add PolyBound.identity (PolyBound.constant 1)) i)) (PolyBound.constant 1)) (PolyBound.mul (PolyBound.constant G) (PolyBound.pow (PolyBound.add (PolyBound.mul (PolyBound.constant 2) (PolyBound.mul (PolyBound.constant 128) (PolyBound.pow (PolyBound.mul (PolyBound.constant 8) (PolyBound.add PolyBound.identity (PolyBound.constant 2))) 2))) (PolyBound.constant 1)) l))) (PolyBound.mul (PolyBound.constant B) (PolyBound.pow (PolyBound.mul (PolyBound.constant 8) (PolyBound.add PolyBound.identity (PolyBound.constant 2))) j))) (PolyBound.constant 1)) (PolyBound.mul (PolyBound.constant F) (PolyBound.pow (PolyBound.add (PolyBound.mul (PolyBound.constant H) (PolyBound.pow (PolyBound.add (PolyBound.mul (PolyBound.constant 3) (PolyBound.mul (PolyBound.constant 128) (PolyBound.pow (PolyBound.mul (PolyBound.constant 8) (PolyBound.add PolyBound.identity (PolyBound.constant 2))) 2))) (PolyBound.constant 2)) g)) (PolyBound.constant 1)) h)))
  obtain ⟨K,e,paid⟩:=poly
  have finalCost:PolyBound (fun n:ℕ=>F*(32*(n+1)^2+1)^h):=(PolyBound.mul (PolyBound.constant F) (PolyBound.pow (PolyBound.add (PolyBound.mul (PolyBound.constant 32) (PolyBound.pow (PolyBound.add PolyBound.identity (PolyBound.constant 1)) 2)) (PolyBound.constant 1)) h))
  obtain ⟨A₂,e₂,finalPrice⟩:=finalCost
  let E:=call D a R;let z:=Preparation.slot a c
  refine ⟨call E z U,Preparation.slot z d,K,e,A₂,e₂,?_⟩;intro w C t sparse
  let p:Loader.Original:=⟨w,C,t⟩;let n:=Loader.measure p;let k:=SparsePhysical.radius w t
  let N:=lengthBase C t k;let V:=volume w k
  have bound:N+1≤8*(n+2):=(Loader.extents p).2.2.2.2
  have sz:boundFile N≤big n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2)
  obtain ⟨u,hu,hp,home,stdout⟩:=prep p
  let x:=Fields.word (SparseBudget.source C t);let y:=Fields.word (state (Loader.start p))
  have pre:=FileCall.from_clock D a x y u ⟨hp,home,stdout⟩
  obtain ⟨seq,ts,path,len,v,hv,rows_⟩:=learn C t k
  obtain ⟨dup,same⟩:=recovered sparse path
  have card:ts.length=(sourceTerms C).card:=by rw [←same,List.toFinset_card_of_nodup dup]
  let q:Job:=⟨p,ts⟩
  have prev:FileCall.Returns Q b (Fields.word (originalPage q)) (Fields.word (found q.ts)) v (B*(N+1)^j):=rows_
  obtain ⟨save,hs,emit⟩:=pack q v (B*(N+1)^j) prev
  rw [Fields.word_bits] at emit
  let n1:=B*(8*(n+2))^j
  let n2:=G*(2*big n+1)^l
  have b1:B*(N+1)^j≤n1:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound j)
  have s1:(originalPage q).length≤big n:=(state_bound C t k _ (first_bound t w)).trans sz
  have s2:(found q.ts).length≤big n:=(found_bound C t k ts len).trans sz
  have b2:G*((originalPage q).length+(found q.ts).length+1)^l≤n2:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) l)
  have saveSpace:=space_mono emit (Nat.add_le_add b2 b1)
  obtain ⟨first_,hh,done_⟩:=FileCall.executed D a R c x y (request ts) u save u (n2+n1) pre saveSpace
  have bitBound:(after q).length+1≤3*big n+2:=by
    change (pair (found q.ts) (originalPage q)).length+1≤_;rw [NativeDfsLeaf.Product.pair_size];omega
  have inputbound:(request ts).1≤H*(3*big n+2)^g:=(outsize q).trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left bitBound g))
  have b3:F*((request ts).1+1)^h≤J n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ inputbound) h)
  obtain ⟨last_,ht,calced⟩:=run_ ts
  obtain ⟨total,time_,final⟩:=FileCall.executed E z U d x (request ts) (Fields.word (result ts)) first_ last_ (max u (n2+n1)) (J n) done_ (space_mono calced b3)
  have eq:result ts=BitStream.low (w+1) (assignments C) []:=by
    rw [result,complete ts dup,same,original_models,Int.cast_natCast,encode_cast]
  rw [eq] at final
  have Vpos:0<V:=(positive w k).trans_eq (visits ..)
  have boundV:v≤V*n1:=hv.trans (Nat.mul_le_mul_left V b1)
  have rawShort:(request ts).1≤32*(w+ts.length+1)^2:=by
    rw [request_length];have prod:=Nat.mul_le_mul (Nat.le_add_left w ts.length) (Nat.le_add_right w ts.length)
    nlinarith
  have short:=((Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.succ_le_succ rawShort) h)).trans (finalPrice (w+ts.length)))
  have bound2:last_≤2^(sourceTerms C).card*(A₂*(w+(sourceTerms C).card+1)^e₂):=by
    rw [←card];exact ht.trans (Nat.mul_le_mul_left _ short)
  have init:u+1+n2+1≤V*(A*(n+1)^i+1+n2+1):=by
    apply le_trans _ (Nat.le_mul_of_pos_left _ Vpos)
    change u≤A*(n+1)^i at hu;omega
  have early:first_+1≤V*L n:=by
    have upper:save≤n2+v:=hs.trans (Nat.add_le_add_right b2 v)
    change first_≤u+1+save at hh
    have dist:V*L n=V*(A*(n+1)^i+1+n2+1)+V*n1:=by dsimp only [L,n2,n1];ring
    rw [dist];omega
  have enough:max (max u (n2+n1)) (J n)≤K*(n+1)^e:=by
    apply le_trans _ (paid n);change u≤A*(n+1)^i at hu;change _≤(A*(n+1)^i+1+n2+n1+1)+J n;omega
  have p1:L n≤K*(n+1)^e:=(Nat.le_add_right ..).trans (paid n)
  exact ⟨total,time_.trans (Nat.add_le_add (early.trans (Nat.mul_le_mul_left V p1)) bound2),space_mono final enough⟩

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.original
