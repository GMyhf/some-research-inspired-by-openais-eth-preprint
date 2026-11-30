import Paper7.NativeGraphQueryMeasure

/-! Isolate the original incidence prefix at a disjoint physical RAM
offset. All source words before the scratch base remain intact while
the real chooser runs, including the complete ring and address bytes. -/
namespace Paper7.NativeGraphQuery
open NativeGraphMeasure NativeGraphProgram NativeGraphTrial NativeGraphLabels NativeGraphTable NativePhysicalSlots.Packing NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionBareRecordRelation

def q0 (i:Fin 14):Term 19:=orig (by decide:14≤19) i
def args7:Fin 7→Term 19:=![q0 0,q0 1,q0 2,q0 3,.var 14,.var 15,.var 17]
def rawLen:Term 19:=(q0 0).times (((Term.var 14).plus (.var 15)).plus (.constant 2))
def base:Term 19:=reserve q0
def localU:Term 19:=Family.Window.term args7 u
def localCap:Term 19:=Family.Window.term args7 end_
def cap:Term 19:=base.plus localCap
def compute:Family 19:=NativeFamilySubcall.code whole args7 rawLen (.constant 0) base localCap

theorem extras (v:Fin 14→ℕ):
    observed v 14=(v 1).size ∧ observed v 15=(v 2).size ∧ observed v 16=(v 4).size ∧
    observed v 17=W (v 3) ∧ observed v 18=2^(v 7):=by
  have e14:(14:Fin 19)=(Fin.last 14).castSucc.castSucc.castSucc.castSucc:=Fin.ext rfl
  have e15:(15:Fin 19)=(Fin.last 15).castSucc.castSucc.castSucc:=Fin.ext rfl
  have e16:(16:Fin 19)=(Fin.last 16).castSucc.castSucc:=Fin.ext rfl
  have e17:(17:Fin 19)=(Fin.last 17).castSucc:=Fin.ext rfl
  have e18:(18:Fin 19)=Fin.last 18:=Fin.ext rfl
  rw [e14,e15,e16,e17,e18];simp only [observed,NativePhysicalSlots.File.found,extend,Fin.lastCases_last,Fin.lastCases_castSucc,true_and,and_true]
  exact pow_mul (2:ℕ) 6 (v 3)

theorem names (v:Fin 14→ℕ):
    Family.Window.args args7 (observed v)=widths (v 0) (v 1) (v 2) (v 3):=by
  have old (j:Fin 14):(q0 j).eval (observed v)=v j:=congrFun (oldFields v) j
  have ex:=extras v
  have w:=vals (widths (v 0) (v 1) (v 2) (v 3)) rfl
  funext i;fin_cases i
  · exact (old 0).trans w.1.symm
  · exact (old 1).trans w.2.1.symm
  · exact (old 2).trans w.2.2.1.symm
  · exact (old 3).trans w.2.2.2.1.symm
  · exact ex.1.trans w.2.2.2.2.1.symm
  · exact ex.2.1.trans w.2.2.2.2.2.1.symm
  · exact ex.2.2.2.1.trans w.2.2.2.2.2.2.symm

theorem raw_len (v:Fin 14→ℕ):rawLen.eval (observed v)=v 0*((v 1).size+(v 2).size+2):=by
  have e: (q0 0).eval (observed v)=v 0:=congrFun (oldFields v) 0
  have w:=extras v
  rw [rawLen,Term.times_value,e];change _*(observed v 14+observed v 15+2)=_;rw [w.1,w.2.1]

theorem pre_bits (v:Fin 14→ℕ) (xs:List Bool) (j:ℕ) (inside:j<size_ v):
    memory (pre v xs) j=memory xs j:=by
  let N:=size_ v
  have shape:pre v xs=List.ofFn (fun i:Fin N=>memory xs (0+i.val:ℕ)):=view_ofFn ..
  have length_:(pre v xs).length=N:=view_length ..
  let i:Fin (pre v xs).length:=⟨j,length_ ▸ inside⟩
  have cell:=memory_at (pre v xs) i
  change memory (pre v xs) j=(pre v xs)[j] at cell
  apply cell.trans;simp only [shape,List.getElem_ofFn,Nat.zero_add]

theorem run_graph (v:Fin 14→ℕ) (xs:List Bool) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool)
    (initial:view (memory xs) 0 (rawEdges x y Y X).length=rawEdges x y Y X):
    let z:=observed v;let n:=size_ v;let t:=widths (v 0) (v 1) (v 2) (v 3)
    let m:=rows 0 (memory (pre v xs)) (compute.rows z);let small:=rows 0 (memory (rawEdges x y Y X)) (whole.rows t)
    (∀j:ℕ,j<n→m j=memory xs j) ∧
    (∀j:ℕ,j<end_.eval t→m (n+j:ℕ)=small j):=by
  let R:=rawEdges x y Y X;let z:=observed v;let N:=size_ v;let t:=widths (v 0) (v 1) (v 2) (v 3)
  have rr:rawLen.eval z=R.length:=(raw_len v).trans (raw_size x y Y X).symm
  have rt:R.length≤N:=by
    change (rawEdges x y Y X).length≤size_ v
    rw [raw_size];have av:(v 1).size≤v 1:=Nat.size_le.mpr Nat.lt_two_pow_self
    have bv:(v 2).size≤v 2:=Nat.size_le.mpr Nat.lt_two_pow_self
    have h:=Nat.mul_le_mul_left (v 0) (by omega:(v 1).size+(v 2).size+2≤v 1+v 2+2)
    unfold size_ sum_;omega
  have bytes:view (memory (pre v xs)) 0 (rawLen.eval z)=R:=by
    rw [rr];apply Eq.trans _ initial;apply view_congr;intro j hj
    exact pre_bits v xs _ (by omega)
  have bv:base.eval z=N:=measured_size v
  have small:localCap.eval z=end_.eval t:=(Family.Window.term_value ..).trans (congrArg (fun q=>end_.eval q) (names v))
  have old:=NativeFamilySubcall.value whole args7 rawLen (.constant 0) base localCap z (memory (pre v xs)) R rr
    (by rw [rr,bv];change 0+R.length≤N;omega) bytes
  have room:=NativeFamilySubcall.live_bound whole args7 rawLen localCap z;rw [small] at room
  refine ⟨?_,?_⟩
  · intro j hj;exact (old.1 j (bv ▸ hj)).trans (pre_bits v xs j hj)
  · intro j hj;have real:=old.2 j (hj.trans room);rw [bv,show Family.Window.args args7 z=t from names v] at real;exact real

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.run_graph
