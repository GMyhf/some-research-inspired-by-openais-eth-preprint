import T2TannerBasisCombined01
import T2OuterDispatchGreedyWhole02
import PhysicalGreedyScoredRounds
import ClauseTannerGreedyMetadata
import T2OuterDispatchPower
import ClauseTannerLaunch
import T2TannerBasisExact06
import T2OuterDispatchMeasuredRaw
import T2OuterDispatchGreedyTariff


set_option maxHeartbeats 2400000


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open SharpETH.Compact (Coeff)
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryCodeParams

def TannerLeaf.greedyLimit (k : Nat) (s : TannerLeaf) := (2*s.m)^s.slots k
def TannerLeaf.greedyRankWidth (k : Nat) (s : TannerLeaf) := s.addrWidth k+1
def TannerLeaf.greedyScoreWidth (s : TannerLeaf) := s.val.1+1
def TannerLeaf.greedySentinel (s : TannerLeaf) := 2^s.val.1+1

theorem greedyBase_fits (k : Nat) (s : TannerLeaf) : 2*s.m<2^s.greedyRankWidth k := by
  have b : 2*s.m<2^s.radixWidth := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*s.m)
  have g : s.radixWidth≤s.addrWidth k := by
    unfold TannerLeaf.addrWidth
    exact Nat.le_mul_of_pos_left _ (greedySlots_pos k s)
  exact b.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (g.trans (Nat.le_succ _)))

def TannerLeaf.powerInput (k : Nat) (s : TannerLeaf) : GreedyPower :=
  ⟨s.slots k,s.greedyRankWidth k,(2*s.m:Nat)⟩

/-- Construct the exclusive search limit literally, but never as a unary datum. -/
theorem actual_greedy_limit (k : Nat) :
    Computes leafWire (fun s=>mask (s.greedyRankWidth k) (s.greedyLimit k)) := by
  let x := actual_greedy_metadata k
  let width := x.second.second.second.successor
  have request : Prints leafWire (fun s=>(UnaryVertex.mk (s.greedyRankWidth k)
      (2*s.m) (greedyBase_fits k s)).raw) := width.both x.second.first
  have digits := request.computes.then_ (actual_unary_vertex.reindex
    (fun s : TannerLeaf=>UnaryVertex.mk (s.greedyRankWidth k) (2*s.m) (greedyBase_fits k s)))
  have base : Computes leafWire (fun s=>encode (s.powerInput k).width (s.powerInput k).base) := by
    apply digits.congr
    intro s
    exact (encode_cast (s.greedyRankWidth k) (2*s.m)).symm
  have packed : Computes leafWire (fun s=>(s.powerInput k).raw) :=
    x.second.second.first.computes.both (width.computes.both base)
  apply (packed.then_ (actual_greedy_power.reindex (TannerLeaf.powerInput k))).congr
  intro s
  change encode (s.greedyRankWidth k)
    (((2*s.m:Nat):Coeff (s.greedyRankWidth k))^s.slots k) = _
  rw [←Nat.cast_pow,encode_cast]
  rfl

theorem sentinel_layout (n : Nat) (hn : 0<n) :
    mask (n+1) (2^n+1) = true :: (List.replicate (n-1) false ++ [true]) := by
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  subst n
  have f : (2^(j+1)+1)/2=2^j := by rw [pow_succ]; omega
  have p : (2^(j+1)+1)%2=1 := by rw [pow_succ]; omega
  change decide ((2^(j+1)+1)%2=1) ::
    BitStream.low (j+1) ((2^(j+1)+1)/2) [] = _
  rw [p,f]
  have q := exclusive_power_mask j
  exact congrArg (true :: ·) q

theorem actual_greedy_sentinel (k : Nat) :
    Prints leafWire (fun s=>mask s.greedyScoreWidth s.greedySentinel) := by
  have n := (actual_greedy_metadata k).first
  have start : Prints leafWire (fun s=>tally (s.val.1-1+1)) := by
    apply n.congr
    intro s
    have pos := s.property.1
    have e : s.val.1=s.val.1-1+1 := by omega
    rw [←e]
  have indices := start.then_ (predecessor (fun s : TannerLeaf=>s.val.1-1))
  have z := indices.then_ (substitute (fun s : TannerLeaf=>tally (s.val.1-1)) (fun _=>[false]))
  apply ((z.append (constant _ [true])).tag true).congr
  intro s
  change _ = mask (s.val.1+1) (2^s.val.1+1)
  rw [sentinel_layout s.val.1 s.property.1]
  simp [tally,←List.map_eq_flatMap]

#print axioms greedyBase_fits
#print axioms actual_greedy_limit
#print axioms sentinel_layout
#print axioms actual_greedy_sentinel
end SharpETH.GeneralSender.ClauseBank



namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.PhysicalGreedy.Rounds

structure GreedySeed where
  leaf : TannerLeaf
  basis : Word

def GreedySeed.raw (s : GreedySeed) := pair (leafWire s.leaf) s.basis

def GreedySeed.frame (k : Nat) (s : GreedySeed) : Frame :=
  configured s.leaf.val.1 (s.leaf.greedyRankWidth k) s.leaf.greedyScoreWidth
    (s.leaf.greedyLimit k) s.leaf.greedySentinel (leafWire s.leaf) s.basis (fun _ _=>0) 0

/-- Print the actual round-zero frame. The numerical score function is
irrelevant because no history has yet been generated. -/
theorem actual_greedy_seed (k : Nat) :
    Computes GreedySeed.raw (fun s=> (s.frame k).encode) := by
  let r := copy GreedySeed.raw
  let metadata := r.first.then_ ((actual_greedy_metadata k).reindex GreedySeed.leaf)
  let n := metadata.first
  let w := metadata.second.second.second.successor
  have fuel : Prints GreedySeed.raw (fun s=>tally (3*s.leaf.val.1)) := by
    apply ((n.append n).append n).congr
    intro s
    simp [tally,Nat.succ_mul]
  have zero : Prints GreedySeed.raw (fun s=>mask (s.leaf.greedyRankWidth k) 0) := by
    apply (w.then_ (substitute (fun s : GreedySeed=>tally (s.leaf.greedyRankWidth k))
      (fun _=>[false]))).congr
    intro s
    rw [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate]
    simp [mask,NativeBinary.low_digits,TannerLeaf.greedyRankWidth,List.replicate_succ]
  let sent := r.first.then_ ((actual_greedy_sentinel k).reindex GreedySeed.leaf)
  let limit := r.first.computes.then_ ((actual_greedy_limit k).reindex GreedySeed.leaf)
  let retained := r.first.both r.second
  let stable := zero.computes.both (sent.computes.both (limit.both retained.computes))
  apply (fuel.computes.both (stable.both (constant _ []).computes)).congr
  intro s
  simp [GreedySeed.frame,configured,Frame.encode,Frame.stable,emitAccepted]

#print axioms actual_greedy_seed
end SharpETH.GeneralSender.ClauseBank

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def measuredLaunch (k : Nat) (s : TannerLeaf) : BasisLauncher k :=
  ⟨s,s.addrWidth k,greedy_addr_fits k s⟩

def measuredSeed (k : Nat) (s : TannerLeaf) : GreedySeed :=
  ⟨s,(measuredLaunch k s).result⟩

/-- From original source only. Width and round-zero words are calculated on
the tape, and the checked basis is the result of the same charged subcall. -/
theorem attach_measured_seed (k : Nat) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a B b : Nat, ∀ (s : TannerLeaf) (t W : Nat),
      FileCall.Returns D d (Fields.word (measuredLaunch k s).raw)
        (Fields.word (measuredLaunch k s).result) t W →
      let P := A*((leafWire s).length+((measuredLaunch k s).result).length+1)^a
      let Q := B*((measuredSeed k s).raw.length+1)^b
      ∃ u ≤ P+t+1+Q,
        FileCall.Returns Z z (Fields.word (leafWire s))
          (Fields.word ((measuredSeed k s).frame k).encode) u (max (P+W) Q) := by
  have ask : Prints leafWire (fun s=>(measuredLaunch k s).raw) :=
    actual_measured_greedy_address k
  let r := copy (fun s : TannerLeaf=>pair (measuredLaunch k s).result (leafWire s))
  have keep : Prints (fun s : TannerLeaf=>pair (measuredLaunch k s).result (leafWire s))
      (fun s=>(measuredSeed k s).raw) := r.second.both r.first
  obtain ⟨P,p,A,a,swap⟩ := callback ask keep D d
  obtain ⟨Q,q,B,b,emit⟩ := (actual_greedy_seed k).reindex (measuredSeed k)
  refine ⟨call P p Q,slot p q,A,a,B,b,?_⟩
  intro s t W found overhead final
  obtain ⟨u,hu,prepared⟩ := swap s t W found
  obtain ⟨v,hv,written⟩ := emit s
  obtain ⟨elapsed,hElapsed,done⟩ :=
    FileCall.executed P p Q q _ _ _ u v _ _ prepared written
  exact ⟨elapsed,hElapsed.trans (Nat.add_le_add (Nat.add_le_add_right hu 1) hv),done⟩

theorem measured_seed_source_run (k : Nat) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∀ s : TannerLeaf, ∃ t W : Nat,
      FileCall.Returns Z z (Fields.word (leafWire s))
        (Fields.word ((measuredSeed k s).frame k).encode) t W := by
  obtain ⟨D,d,basis⟩ := actual_canonical_basis_launcher k
  obtain ⟨Z,z,A,a,B,b,run_⟩ := attach_measured_seed k D d
  refine ⟨Z,z,?_⟩
  intro s
  obtain ⟨t,W,done⟩ := basis (measuredLaunch k s)
  obtain ⟨u,hu,ready⟩ := run_ s t W done
  exact ⟨u,_,ready⟩

#print axioms attach_measured_seed
#print axioms measured_seed_source_run
end SharpETH.GeneralSender.ClauseBank

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.PhysicalGreedy.Rounds
open NativeDfsLeaf.MaskFile (mask)

def measuredPlan {k : Nat} (leaf : TannerLeaf) (table : BankContext k)
    (n : table.n = leaf.val.1) (m : table.clauses.length = leaf.m)
    (w : table.w = leaf.addrWidth k) : GreedyPlan k where
  table := table
  nPos := n.symm ▸ leaf.property.1
  B := leaf.B k
  Bpos := by unfold TannerLeaf.B certifiedB occurrenceCap; positivity
  digitFit := by rw [m,w]; exact (greedyBase_fits k leaf).le
  limitFit := by rw [m,w]; exact greedy_limit_fits k leaf

/-- Formats the true round-zero state. The only remaining equality is on
the concrete basis bytes: each original row and each doubled digit must
match, not merely the abstract syndrome. -/
theorem measured_seed_plan_match {k : Nat} (leaf : TannerLeaf) (table : BankContext k)
    (n : table.n = leaf.val.1)
    (rows : table.clauses.map (List.map Subtype.val) = leaf.val.2)
    (m : table.clauses.length = leaf.m)
    (w : table.w = leaf.addrWidth k)
    (basis : let p := measuredPlan leaf table n m w
      let u := p.measured 0 0 p.limitPos
      (measuredSeed k leaf).basis = basisPayload u (p.basisFrames u rfl rfl)) :
    ((measuredSeed k leaf).frame k).encode = ((measuredPlan leaf table n m w).cs 0).encode := by
  let p := measuredPlan leaf table n m w
  let u := p.measured 0 0 p.limitPos
  have s : p.source = leafWire leaf := by
    change SharpUpper.Canonical.source table.n (table.clauses.map (List.map Subtype.val)) = _
    calc
      _ = SharpUpper.Canonical.source table.n leaf.val.2 :=
        congrArg (SharpUpper.Canonical.source table.n) rows
      _ = leafWire leaf :=
        congrArg (fun j=>SharpUpper.Canonical.source j leaf.val.2) n
  have lim : p.limit = leaf.greedyLimit k := by
    change (2*table.clauses.length)^distanceDenom table.clauses.length (leaf.B k) = _
    (rw [m]; rfl)
  have rank : p.table.w+1 = leaf.greedyRankWidth k := by change table.w+1=_; (rw [w]; rfl)
  have score : p.table.n+1 = leaf.greedyScoreWidth := by change table.n+1=_; (rw [n]; rfl)
  have top : p.top = leaf.greedySentinel := by change 2^table.n+1=_; (rw [n]; rfl)
  change (configured leaf.val.1 (leaf.greedyRankWidth k) leaf.greedyScoreWidth
    (leaf.greedyLimit k) leaf.greedySentinel (leafWire leaf) (measuredSeed k leaf).basis
    (fun _ _=>0) 0).encode =
    (configured p.table.n (p.table.w+1) (p.table.n+1) p.limit p.top p.source
      (basisPayload u (p.basisFrames u rfl rfl)) p.score 0).encode
  rw [rank,score,lim,top,s,basis,show p.table.n=leaf.val.1 from n]
  rfl

#print axioms measuredPlan
#print axioms measured_seed_plan_match
end SharpETH.GeneralSender.ClauseBank

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner

private theorem compare_basis_words {m m' B a a' : Nat} (he : m=m') (we : a=a')
    (hm : 0<m) (hm' : 0<m') (hb : 0<B) :
    exactBasisBank a (basisOneSide m B+basisOneSide m B) m
      (fun j i=>positiveRows m B hm hb ((basisAxis m B).symm j) i) =
    exactBasisBank a' (basisOneSide m' B+basisOneSide m' B) m'
      (fun j i=>positiveRows m' B hm' hb ((basisAxis m' B).symm j) i) := by
  cases he
  cases we
  rfl

/-- The selected row sequence equals the actual initial basis bank,
including the doubled packed columns, with a causal exact producer. -/
theorem measured_seed_basis_match {k : Nat} (leaf : TannerLeaf) (table : BankContext k)
    (n : table.n = leaf.val.1) (m : table.clauses.length = leaf.m)
    (w : table.w = leaf.addrWidth k) :
    let p := measuredPlan leaf table n m w
    let u := p.measured 0 0 p.limitPos
    (measuredSeed k leaf).basis = basisPayload u (p.basisFrames u rfl rfl) := by
  let p := measuredPlan leaf table n m w
  let u := p.measured 0 0 p.limitPos
  let B := leaf.B k
  let hb : 0<B := p.Bpos
  let a : BasisLauncher k := measuredLaunch k leaf
  change a.result = basisPayload u (p.basisFrames u rfl rfl)
  rw [launcher_result_original_basis a]
  change pair (tally B)
    (exactBasisBank (leaf.addrWidth k) (basisOneSide leaf.m B+basisOneSide leaf.m B) leaf.m
      (fun j i=>positiveRows leaf.m B leaf.property.2 hb ((basisAxis leaf.m B).symm j) i)) = _
  let q := basisOneSide table.clauses.length B+basisOneSide table.clauses.length B
  let coef : Fin q → BooleanRow table := fun j i=>
      positiveRows table.clauses.length B table.inhabitedBank hb
        ((basisAxis table.clauses.length B).symm j) i
  unfold basisPayload
  change pair _ _ =
    pair (tally B) (serialInput table.rankWord
      (table.basisFrames u.cap (List.ofFn coef)))
  apply congrArg (pair (tally B))
  exact (compare_basis_words m.symm w.symm leaf.property.2 table.inhabitedBank hb).trans
    (exactBasisBank_receiver table u.cap coef)

#print axioms measured_seed_basis_match
end SharpETH.GeneralSender.ClauseBank

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open NativeDfsControl.Exchange.Controller
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH.Compact.NativeIncidenceEnvelope (Query)

def RawParityFileLaw (D : Decider) (d : Fin D.k) (q : Query) (T W : Nat) : Prop :=
  ∃ t ≤ T, FileCall.Returns D d (Fields.word q.input)
    (Fields.word (lowBits (q.n+1) (sourceCount q))) t W

/-- Quantitative join for the actual seeded solver. The seed and raw dense
premises are independent ordinary machines fixed before the input, not
abstract counts nor assumed executions of the joined solver. The charged
seed cap is combined additively in time and by max in workspace. -/
theorem measured_native_leaf_charged {k : Nat}
    (S : Decider) (ss : Fin S.k) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ R : GreedyTariff,
      ∀ (leaf : TannerLeaf) (table : BankContext k)
      (n : table.n = leaf.val.1)
      (_rows : table.clauses.map (List.map Subtype.val) = leaf.val.2)
      (m : table.clauses.length = leaf.m) (w : table.w = leaf.addrWidth k)
      (seedT seedW : Nat) (T W : Nat → Nat → Nat) (finishT finishW : Nat),
      let p := measuredPlan leaf table n m w
      FileCall.Returns S ss (Fields.word (leafWire leaf))
        (Fields.word ((measuredSeed k leaf).frame k).encode) seedT seedW →
      (∀ j : Fin (3*p.table.n), ∀ i : Fin p.limit,
        let x := activeAt p j i
        RawParityFileLaw D d (withBasisScore x.request x.frames) (T j i) (W j i)) →
      RawParityFileLaw D d (withBasisFinal p.final p.final.selectedRows) finishT finishW →
      ∃ t ≤ seedT+1+R.clock p T finishT,
        FileCall.Returns Z z (Fields.word (leafWire leaf))
          (Fields.word (mask (table.n+1) table.satCount)) t (max seedW (R.room p W finishW)) := by
  obtain ⟨G,g,J,f,A,a,B,b,C,c,K,h,V,e,solve⟩ := actual_measured_greedy_from_dense (k:=k) D d
  refine ⟨call S ss G,slot ss g,⟨J,f,A,a,B,b,C,c,K,h,V,e⟩,?_⟩
  intro leaf table n rows m w seedT seedW T W finishT finishW p prepared raw finish
  obtain ⟨each,last⟩ := measured_rounds_from_raw D d p T W finishT finishW raw finish
  obtain ⟨v,hv,computed⟩ := solve p T W finishT finishW each last
  rw [measured_seed_plan_match leaf table n rows m w (measured_seed_basis_match leaf table n m w)] at prepared
  obtain ⟨y,hy,done⟩ := FileCall.executed S ss G g _ _ _ seedT v _ _ prepared computed
  exact ⟨y,hy.trans (Nat.add_le_add_left hv _),done⟩

#print axioms measured_native_leaf_charged
end SharpETH.GeneralSender.ClauseBank
