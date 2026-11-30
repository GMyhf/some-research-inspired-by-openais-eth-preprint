import Paper7.NativeDfsRootCoordinates
/-! Read the original scalar-coefficient file. For each V coefficient
copy its p genuine bits into the low U coordinate, fill the w−p
upper positions and write every other U coordinate as a zero word. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.RootWord
open FinitePrecision NativeBinary Polynomial MainReconstruction
open PermissionCoordinateInput PermissionJetRingRegisters PermissionCompanionPolynomial NativeMoment
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open NativePhysicalSlots.Stream PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

def dims (p w ell e:ℕ):Fin 4→ℕ:=![p,w,ell,e]
def room:Term 4:=(Term.var 0).times (.var 2)
def limit:Term 4:=(((Term.var 0).plus (.var 1)).plus ((Term.var 2).plus (.var 3))).plus (.constant 1)
def rowCell:Plan 6:=
  let p:=(Term.var (k:=4) 0).up.up;let w:=(Term.var (k:=4) 1).up.up
  switch (.pure_ (.eq index (.constant 0)))
    (.seq (interval (p.times index.up) p) (many (w.minus p) false)) (many w false)
def script:Plan 4:=times (.var 2) (times (Term.var (k:=4) 3).up rowCell)

theorem filled (p w ell e:ℕ) (xs:ℕ→Word p) (valid:p≤w):
    let v:=dims p w ell e;let data:=words p ell xs
    text_ (limit.eval v) (memory data) (room.eval v) script v=
      blocks ell (fun r=>words w e (fun j=>if j=0 then ((xs r).val:Word w) else 0)):=by
  let v:=dims p w ell e;let data:=words p ell xs;let m:=memory data;let U:=limit.eval v;let C:=room.eval v
  have cap:C=p*ell:=by change ((Term.var (k:=4) 0).times (.var 2)).eval v=_;rw [Term.times_value];rfl
  have budget:U=(p+w)+(ell+e)+1:=rfl
  change text_ U m C (times _ _) v=_
  rw [repeat_ _ _ _ _ _ _ (by change ell≤U;omega)]
  apply List.flatMap_congr;intro r hr
  let z:=extend v r
  have rIn:r<ell:=List.mem_range.mp hr
  have nrow:(Term.var (k:=4) 3).up.eval z=e:=by rw [Term.lifted];rfl
  rw [repeat_ _ _ _ _ _ _ (by rw [nrow];omega),nrow]
  apply List.flatMap_congr;intro j _
  let b:=extend z j
  let pp:=(Term.var (k:=4) 0).up.up;let ww:=(Term.var (k:=4) 1).up.up
  have px:pp.eval b=p:=by simp only [pp,b,z,Term.lifted];rfl
  have wx:ww.eval b=w:=by simp only [ww,b,z,Term.lifted];rfl
  have pos:(pp.times index.up).eval b=p*r:=by rw [Term.times_value,px,Term.lifted,index_value]
  have raw:view m (p*r) p=encode p (xs r):=by
    have q:=blocks_field p ell 0 r (fun i=>encode p (xs i)) (fun i=>encode_length (xs i)) m rIn (memory_view data)
    simpa only [Nat.zero_add] using q
  change text_ U m C rowCell b=encode w (if j=0 then ((xs r).val:Word w) else 0)
  rw [rowCell,switch_]
  have predicate:(Rel.pure_ (.eq index (.constant 0))).holds b m C↔j=0:=by change index.eval b=0↔_;rw [index_value]
  by_cases zero:j=0
  · rw [if_pos (predicate.mpr zero),if_pos zero,text_,interval_ _ _ _ _ _ _ (by change pp.eval b≤U;omega) (by
      change (pp.times index.up).eval b+pp.eval b≤C;rw [pos,px,cap];simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p rIn),
      pos,px,raw,many_ _ _ _ _ _ _ (by change ww.eval b-pp.eval b≤U;omega)]
    change _++List.replicate (ww.eval b-pp.eval b) false=_
    rw [wx,px];exact (FrozenInput.extension p w valid (xs r)).symm
  · rw [if_neg (fun h=>zero (predicate.mp h)),if_neg zero,many_ _ _ _ _ _ _ (by change ww.eval b≤U;omega),wx]
    rw [show (0:Word w)=(0:ℕ) by simp,encode_cast,low_zero]

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (n:ℕ) (deg:f.natDegree=n+1) (p w ell:ℕ) (xs:ℕ→Word p),p≤w→
      Fields.bits (F (RawFamily.binarySource (by decide:4≤252) (dims p w ell (n+1)) (words p ell xs)))=
      xBlock w ell (n+1) (array f hm deg (lift f w ell xs)):=by
  obtain ⟨D,o,F,A,e,clk,emit⟩:=physical (by decide:4≤252) .empty script limit room
  refine ⟨D,o,F,A,e,clk,?_⟩;intro f hm n deg p w ell xs valid
  let v:=dims p w ell (n+1)
  have ret:=emit v (words p ell xs) (Nat.zero_lt_succ _)
  simp only [Family.rows,rows] at ret
  apply ret.trans;apply (filled p w ell (n+1) xs valid).trans
  rw [flatten _ _ _ _ (Nat.zero_lt_succ _)]
  apply List.flatMap_congr;intro r hr;apply List.flatMap_congr;intro i hi
  exact congrArg (encode w) (entry f hm deg w ell xs ⟨r,List.mem_range.mp hr⟩ ⟨i,List.mem_range.mp hi⟩).symm
end Paper7.NativeDfsLeaf.RootWord
#print axioms Paper7.NativeDfsLeaf.RootWord.ordinary
