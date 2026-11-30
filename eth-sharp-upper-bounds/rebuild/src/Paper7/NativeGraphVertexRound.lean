import Paper7.NativeGraphAllSamples

/-! Each chronological key receives its own physical block of trial
counts and a committed winner row. The indexing arithmetic is fixed
for all graph sizes. -/
namespace Paper7.NativeGraphTrial
open NativeGraphLabels NativePhysicalSlots.Packing NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree
open PermissionBareRecordRelation PermissionExposedCompactRank
attribute [local instance] Classical.propDecidable

abbrev Dims (k:ℕ):=Fin 6→Term k
def up (q:Dims k):Dims (k+1):=fun j=>(q j).up
def entries (E W:ℕ):=E*E*W^4
def sizeT (E W:Term k):Term k:=(E.times E).times (power4 W)
theorem size_ (E W:Term k) (v:Fin k→ℕ):(sizeT E W).eval v=entries (E.eval v) (W.eval v):=by
  simp only [sizeT,power4,entries,Term.times_value];ring

def offset (q:Dims k):Term k:=(workspace (sizeT (q 0) (q 3))).times (q 3)
def stride (q:Dims k):Term k:=(offset q).plus (q 3)
def beginT (q:Dims k) (t:Term k):Term k:=(q 5).plus ((stride q).times t)
def off (N W:ℕ):=width N*W
def str (N W:ℕ):=off N W+W
def begin_ (base N W j:ℕ):=base+str N W*j
def handles (q:Dims k) (t c:Term k):Handles k:=![q 0,q 1,q 2,q 3,q 4,q 5,stride q,offset q,t,c]
def ids_ (E V B W pts root N t c:ℕ):Fin 10→ℕ:=![E,V,B,W,pts,root,str N W,off N W,t,c]
def predicate (q:Dims k) (t:Term k):Rel (k+2):=
  allSamples (handles (up (up q)) t.up.up index.up) index
def execute (q:Dims k) (t:Term k):Family k:=oneRound (q 3) (sizeT (q 0) (q 3)) (beginT q t) (predicate q t)
def run (q:Dims k):Family k:=.each ((q 1).plus (q 2)) (execute (up q) index)

theorem sizes (q:Dims k) (v:Fin k→ℕ):
    let N:=entries ((q 0).eval v) ((q 3).eval v);let W:=(q 3).eval v
    (offset q).eval v=off N W ∧ (stride q).eval v=str N W:=by
  simp only [offset,stride,off,str,Term.plus,Term.eval,Bin.eval,Term.times_value,fee,size_,and_self]

theorem at_begin (q:Dims k) (t:Term k) (v:Fin k→ℕ):(beginT q t).eval v=
    begin_ ((q 5).eval v) (entries ((q 0).eval v) ((q 3).eval v)) ((q 3).eval v) (t.eval v):=by
  simp only [beginT,begin_,Term.plus,Term.eval,Bin.eval,Term.times_value,(sizes q v).2]

theorem files (q:Dims k) (t:Term k) (v:Fin k→ℕ) (c i:ℕ):
    environment (handles (up (up q)) t.up.up index.up) (extend (extend v c) i)=
      ids_ ((q 0).eval v) ((q 1).eval v) ((q 2).eval v) ((q 3).eval v) ((q 4).eval v) ((q 5).eval v)
        (entries ((q 0).eval v) ((q 3).eval v)) (t.eval v) c:=by
  funext j;fin_cases j <;>simp [environment,handles,ids_,up,sizes,Term.lifted,index_value]

theorem rank_congr (p q:ℕ→Bool) (n:ℕ) (eq:∀i<n,p i=q i):PermissionExposedCompactRank.rank p n=PermissionExposedCompactRank.rank q n:=by
  simp only [PermissionExposedCompactRank.rank,PermissionExposedCountShift.count_sum];exact Finset.sum_congr rfl (fun i _=>congrArg Bool.toNat (eq _ i.isLt))

theorem winner_congr {W:ℕ} (hp:0<W) (p q:ℕ→ℕ) (eq:∀j<W,p j=q j):winner W hp p=winner W hp q:=by
  apply (unique_best q hp _).mp
  intro c hc;let w:=winner W hp p
  have s:=best p hp c hc
  rw [eq _ w.isLt,eq _ hc] at s;exact s

theorem winner_cast {n m:ℕ} (e:n=m) (hp:0<n) (hq:0<m) (p q:ℕ→ℕ) (same:∀c<m,p c=q c):
    (winner n hp p).val=(winner m hq q).val:=by
  subst m;exact congrArg Fin.val (winner_congr hp p q same)

theorem selected_vertex (q:Dims k) (t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (dims:(q 0).eval v=E ∧ (q 1).eval v=V ∧ (q 2).eval v=B ∧ (q 3).eval v=W a)
    (p:pins m ((beginT q t).eval v) ((q 4).eval v) V B E (ids x) (ids y))
    (old:Past m ((beginT q t).eval v) ((q 5).eval v) (str (tests E a) (W a)) (off (tests E a) (W a)) (W a) (t.eval v) (history x y a)):
    let N:=tests E a;let W:=W a;let base:=(beginT q t).eval v
    let out:=rows 0 m ((execute q t).rows v)
    agree base out m ∧ ∀c<W,out (slot base N W+c:ℕ)=decide (history x y a (t.eval v)=c):=by
  obtain ⟨ed,vl,vr,ws⟩:=dims
  let K:=W a;let N:=tests E a;let base:=(beginT q t).eval v;let T:=t.eval v
  have hp:0<(q 3).eval v:=by rw [ws];unfold W;positivity
  have n_: (sizeT (q 0) (q 3)).eval v=N:=by rw [size_,ed,ws];rfl
  let test_:=predicate q t
  let prices':=fun c=>PermissionExposedCompactRank.rank (observes test_ v m base c) N
  have word (c:ℕ) (good:c<K):prices' c=prices x y (state x y a T) T c:=by
    have trial_:(PermissionExposedCompactRank.rank (observes test_ v m base c) N)=PermissionExposedCompactRank.rank (flag x y (trial (state x y a T) T c)) N:=by
      apply rank_congr;intro i hi
      let g:=ids_ E V B K ((q 4).eval v) ((q 5).eval v) N T c
      have field:environment (handles (up (up q)) t.up.up index.up) (extend (extend v c) i)=g:=by
        rw [files,ed,vl,vr,ws];rfl
      have answer:=all_cases (handles (up (up q)) t.up.up index.up) index (extend (extend v c) i) m base g x y field
        ⟨rfl,rfl,rfl,rfl⟩ p old good ⟨i,hi⟩ (index_value ..)
      apply Bool.eq_iff_iff.mpr
      simp only [observes,test_,predicate,decide_eq_true_eq,flag,dif_pos (show i<tests E a from hi)]
      exact answer
    exact trial_.trans (tally ..)
  obtain ⟨keep,one⟩:=round_run (q 3) (sizeT (q 0) (q 3)) (beginT q t) test_ v m hp
  rw [n_] at one
  refine ⟨keep,?_⟩;intro c hc
  have hp':0<K:=by dsimp [K,W];positivity
  let c₀:Fin ((q 3).eval v):=⟨c,by rwa [ws]⟩
  have eq : (winner ((q 3).eval v) hp prices').val=history x y a T:=
    winner_cast ws hp hp' prices' (prices x y (state x y a T) T) word
  have iff_:(c₀=winner ((q 3).eval v) hp prices')↔history x y a T=c:=
    ⟨fun e=>eq.symm.trans (congrArg Fin.val e).symm,fun e=>Fin.ext (e.symm.trans eq.symm)⟩
  have bit:=one c₀
  change rows 0 m ((execute q t).rows v) (slot base N ((q 3).eval v)+c:ℕ)=decide (c₀=winner ((q 3).eval v) hp prices') at bit
  have dst:slot base N ((q 3).eval v)+c=slot base N K+c:=congrArg (fun s=>slot base N s+c) ws
  rw [dst] at bit
  exact bit.trans (by apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using iff_)

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.selected_vertex
