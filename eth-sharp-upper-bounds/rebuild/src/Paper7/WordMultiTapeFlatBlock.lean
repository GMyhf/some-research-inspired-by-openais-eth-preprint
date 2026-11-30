import Paper7.WordMultiTapeFlatAIG

/-! Flatten every existing multioutput Block, including standard-library
AIGs, to one physically addressed record for each charged primitive gate.
Shared wiring and inverted edges are resolved as signed numeric references. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter GateClauses

structure Net (O : Type) where
  body : List Row
  out : O→Sig

def lower : {I O : Type}→(c : Block I O)→(I→Sig)→ℕ→Net O
  | _,_,.wire f,p,_=>⟨[],p ∘ f⟩
  | _,_,.constant b,_,base=>⟨[constantRow base b],fun _=>⟨base,false⟩⟩
  | _,_,.binary f i j,p,base=>⟨[binaryRow base f (p i) (p j)],fun _=>⟨base,false⟩⟩
  | _,_,.seq a b,p,base=>
    let l:=lower a p base
    let r:=lower b l.out (base+a.gates)
    ⟨l.body++r.body,r.out⟩
  | _,_,.fork a b,p,base=>
    let l:=lower a p base
    let r:=lower b p (base+a.gates)
    ⟨l.body++r.body,Sum.elim l.out r.out⟩
  | _,_,.aig G ins out,p,base=>
    ⟨prefixRows (aigGate G (p ∘ ins) base) G.decls.size le_rfl,fun i=>⟨base+(out i).gate,(out i).invert⟩⟩

structure Correct {I O : Type} (c : Block I O) (p : I→Sig) (base : ℕ) (B : Net O) : Prop where
  length : B.body.length=c.gates
  above : Above base B.body
  inside : Inside (base+c.gates) B.body
  outputs (j : O) : (B.out j).cell<base+c.gates
  value (m : ℤ→Bool) : (fun j=>sample (rows 0 m B.body) (B.out j))=c.run (fun i=>sample m (p i))

theorem extend_inside {u v : ℕ} (h : u≤v) {rs : List Row} (inside : Inside u rs) : Inside v rs := by
  intro r hr
  obtain ⟨a,b,c⟩:=inside r hr
  exact ⟨a.trans_le h,b.trans_le h,c.trans_le h⟩

theorem combine_ranges (l r : List Row) (b a c : ℕ) (low : Above b l) (high : Above (b+a) r)
    (left : Inside (b+a) l) (right : Inside (b+a+c) r) : Above b (l++r) ∧ Inside (b+(a+c)) (l++r) := by
  constructor
  · intro y h
    exact (List.mem_append.mp h).elim (low y) (fun h'=>(Nat.le_add_right b a).trans (high y h'))
  · intro y h
    rw [←Nat.add_assoc]
    exact (List.mem_append.mp h).elim (extend_inside (Nat.le_add_right (b+a) c) left y) (right y)

theorem signed_unchanged (m : ℤ→Bool) (base : ℕ) (rs : List Row) (above : Above base rs) (p : Sig) (lo : p.cell<base) :
    sample (rows 0 m rs) p=sample m p := congrArg (fun x=>xor x p.invert) (unchanged m base rs above _ lo)

theorem correct {I O : Type} (c : Block I O) (p : I→Sig) (base : ℕ) (fit : ∀i,(p i).cell<base) :
    Correct c p base (lower c p base) := by
  induction c generalizing base with
  | wire f=>
    refine ⟨rfl,by simp [lower,Above],by simp [lower,Inside],fun j=>?_,fun _=>rfl⟩
    exact fit (f j)
  | constant b=>
    refine ⟨rfl,by simp [lower,Above,constantRow],?_,fun _=>Nat.lt_succ_self _,?_⟩
    · simp [Inside,lower,constantRow,Block.gates]
    · intro m
      funext j
      change xor (writeRow 0 m (constantRow base b) (constantRow base b).dst) false = b
      rw [last_write,read_constant,Bool.xor_false]
  | binary op i j=>
    refine ⟨rfl,by simp [lower,Above,binaryRow],?_,fun _=>Nat.lt_succ_self _,?_⟩
    · simp [Inside,lower,binaryRow,Block.gates]
      exact ⟨(fit i).trans_le (Nat.le_succ _),(fit j).trans_le (Nat.le_succ _)⟩
    · intro m
      funext u
      change xor (writeRow 0 m (binaryRow base op (p i) (p j)) (binaryRow base op (p i) (p j)).dst) false=_
      rw [last_write,read_binary,Bool.xor_false]
      rfl
  | seq a b ha hb=>
    let L:=lower a p base
    let R:=lower b L.out (base+a.gates)
    have A:=ha p base fit
    have B:=hb L.out (base+a.gates) A.outputs
    have ranges:=combine_ranges L.body R.body base a.gates b.gates A.above B.above A.inside B.inside
    refine ⟨by change (L.body++R.body).length=a.gates+b.gates; rw [List.length_append,A.length,B.length],
      ranges.1,ranges.2,fun j=>?_,?_⟩
    · exact (B.outputs j).trans_le (Nat.add_assoc ..).le
    · intro m
      change (fun j=>sample (rows 0 m (L.body++R.body)) (R.out j))=b.run (a.run _)
      rw [rows_append,B.value]
      exact congrArg b.run (A.value m)
  | fork a b ha hb=>
    let L:=lower a p base
    let R:=lower b p (base+a.gates)
    have A:=ha p base fit
    have B:=hb p (base+a.gates) (fun i=>(fit i).trans_le (Nat.le_add_right _ _))
    have ranges:=combine_ranges L.body R.body base a.gates b.gates A.above B.above A.inside B.inside
    refine ⟨by change (L.body++R.body).length=a.gates+b.gates; rw [List.length_append,A.length,B.length],
      ranges.1,ranges.2,?_,?_⟩
    · rintro (j|j)
      · exact (A.outputs j).trans_le (by change base+a.gates≤base+(a.gates+b.gates);omega)
      · exact (B.outputs j).trans_le (Nat.add_assoc ..).le
    · intro m
      let v:=rows 0 m L.body
      have source : (fun i=>sample v (p i))=(fun i=>sample m (p i)) :=
        funext (fun i=>signed_unchanged m base L.body A.above (p i) (fit i))
      funext j
      change sample (rows 0 m (L.body++R.body)) (Sum.elim L.out R.out j)=_
      rw [rows_append]
      cases j with
      | inl z=>exact (signed_unchanged v _ R.body B.above (L.out z) (A.outputs z)).trans (congrFun (A.value m) z)
      | inr z=>exact (congrFun (B.value v) z).trans (congrFun (congrArg b.run source) z)
  | @aig I O n G ins out=>
    let r:=aigGate G (p ∘ ins) base
    let limit:=fun i=>fit (ins i)
    refine ⟨prefix_length _ _ _,?_,?_,?_,?_⟩
    · intro gate hg
      obtain ⟨i,_,eq⟩:=prefix_mem r _ _ gate hg
      rw [eq,aig_dest]
      omega
    · intro gate hg
      obtain ⟨i,_,rfl⟩:=prefix_mem r _ _ gate hg
      exact aig_bounds G (p ∘ ins) base limit i
    · intro j
      exact Nat.add_lt_add_left (out j).hgate base
    · intro m
      funext j
      have val:=aig_prefix G (p ∘ ins) base limit m G.decls.size le_rfl ⟨(out j).gate,(out j).hgate⟩ (out j).hgate
      exact congrArg (fun b=>xor b (out j).invert) val

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.correct
