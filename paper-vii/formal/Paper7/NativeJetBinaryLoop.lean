import Paper7.NativeJetBinaryRound

/-! Read exponent digits in their actual most-significant-first source
order. Each bit uses the same original operand and original multiplication
table, and the loop performs two genuine full products per digit. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell Polynomial
open scoped Polynomial

def pos (w ell e d i : ℕ):=d+5*size w ell e*i
def file (w ell e a t flag d count : ℕ):List Row:=
  (List.range count).flatMap (fun i=>stage w ell e a t (flag+i) (pos w ell e d i))
def number (bit : ℕ→Bool):ℕ→ℕ
  | 0=>0
  | i+1=>2*number bit i+if bit i then 1 else 0

theorem run_ (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a t flag d cap:ℕ) (x:AlgebraWord f w ell)
    (ha:a+size w ell (n+1)≤d) (ht:t+w*((n+1)*(n+1)*(n+1))≤d) (hf:flag+cap≤d)
    (ax:rep f hm degree m a x) (one:rep f hm degree m d (1:AlgebraWord f w ell))
    (tc:tableHolds m (n+1) t (table (n:=n) f w)) (count:ℕ) (bound:count≤cap):
    let out:=rows 0 m (file w ell (n+1) a t flag d count)
    (∀j:ℕ,j<d → out j=m j) ∧
      rep f hm degree out (pos w ell (n+1) d count) (x^number (fun i=>m (flag+i:ℕ)) count):=by
  let e:=n+1
  induction count with
  | zero=>simp only [file,List.range_zero,List.flatMap_nil,rows,pos,Nat.mul_zero,Nat.add_zero,number,pow_zero]
          exact ⟨fun _ _=>trivial,one⟩
  | succ i ih=>
    have earlier:=ih (by omega)
    let p:=pos w ell e d i
    let mid:=rows 0 m (file w ell e a t flag d i)
    have dp:d≤p:=Nat.le_add_right _ _
    have ax':rep f hm degree mid a x:=unchanged f hm degree x earlier.1 ha ax
    have tc':tableHolds mid e t (table (n:=n) f w):=table_keep _ m mid earlier.1 ht tc
    have live:flag+i<d:=by omega
    have same:mid (flag+i:ℕ)=m (flag+i:ℕ):=earlier.1 _ live
    have step_:=executed f hm degree mid a t (flag+i) p x (x^number (fun j=>m (flag+j:ℕ)) i)
      (ha.trans dp) (ht.trans dp) (live.trans_le dp) ax' earlier.2 tc'
    dsimp only at step_
    rw [same,advance_power] at step_
    have more:file w ell e a t flag d (i+1)=file w ell e a t flag d i++stage w ell e a t (flag+i) p:=by
      simp only [file,List.range_succ,List.flatMap_append,List.flatMap_singleton,p]
    have place:pos w ell e d (i+1)=p+5*size w ell e:=by unfold p pos;ring
    dsimp only;rw [more,rows_append,place]
    exact ⟨fun j hj=>(step_.1 j (hj.trans_le dp)).trans (earlier.1 j hj),step_.2⟩

#print axioms run_
end Paper7.NativeJetBinaryPower
