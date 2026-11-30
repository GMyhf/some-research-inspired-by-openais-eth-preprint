import Paper7.AlgebraBridgeOrdinaryCoreTerminal
import Paper7.NativeValueCNFCompactWords

/-! One actual ordinary endpoint-query invocation, with its time and
space charged once. The queried file has only the smaller graph's own
vertices. Its binary answer is genuinely widened and multiplied with
the saved binary factor; it is never expanded into unary. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Query Plan value)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

theorem width_mono {m n:ℕ} (h:m≤n):width m≤width n:=
  Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right h 2)) 2

theorem query_fits (q:Query):value q<2^width q.n:=by
  apply factorial_fits (le_refl q.n)
  simpa only [Fintype.card_perm,Fintype.card_fin] using
    Finset.card_le_univ (PermissionBridgeBrute.paths q.graph q.start q.last)

structure AskJob where
  total:ℕ
  factor:ℕ
  query:Query
  bounded:query.n≤total

namespace AskJob
def plan (p:AskJob):Plan:=⟨p.factor,some p.query⟩
def raw (p:AskJob):Word:=true::pair (tally p.total) (optionalWord p.total (some p.plan))
def replyWord (p:AskJob):Word:=NativeBinary.encode (width p.query.n)
  (value p.query:FinitePrecision.Word (width p.query.n))
def result (p:AskJob):Word:=reply (width p.total) (some (p.factor*value p.query))
def returned (p:AskJob):Word:=pair p.replyWord p.raw

theorem before:Prints raw (fun p=>CoreQuery.raw p.query):=by
  have body:=dropOne (fun _:AskJob=>true) (fun p=>pair (tally p.total) (optionalWord p.total (some p.plan)))
  have plan_:Prints raw (fun p=>word p.total p.plan):=body.second.then_
    (dropOne (fun _:AskJob=>true) (fun p=>word p.total p.plan))
  exact plan_.second.then_ (dropOne (fun _:AskJob=>true) (fun p=>CoreQuery.raw p.query))

set_option maxHeartbeats 1600000 in
theorem after:Prints returned result:=by
  have src:Prints returned returned:=copy returned
  have saved:=src.second.then_ (dropOne (fun _:AskJob=>true)
    (fun p=>pair (tally p.total) (optionalWord p.total (some p.plan))))
  have plan_:Prints returned (fun p=>word p.total p.plan):=saved.second.then_
    (dropOne (fun _:AskJob=>true) (fun p=>word p.total p.plan))
  have query_:Prints returned (fun p=>CoreQuery.raw p.query):=src.second.then_ before
  have n:N returned (fun p=>p.total):=saved.first.computes
  have m:N returned (fun p=>p.query.n):=query_.first.first.computes
  have wide:N returned (fun p=>width p.total):=plus (mul n (plus n (const returned 2))) (const returned 2)
  have narrow:N returned (fun p=>width p.query.n):=plus (mul m (plus m (const returned 2))) (const returned 2)
  have factor:Words.Out returned (fun p=>width p.total) (fun p=>(p.factor:ℤ)):=
    plan_.first.computes.congr (fun _=>by simp only [Int.cast_natCast];rfl)
  have count:Words.Out returned (fun p=>width p.query.n) (fun p=>(value p.query:ℤ)):=
    src.first.computes.congr (fun _=>by simp only [Int.cast_natCast];rfl)
  have big:=NativeValueOracle.CNFPad.big (fun p:AskJob=>query_fits p.query) count
  have extended:=NativeValueOracle.CNFPad.widen (fun p:AskJob=>width_mono p.bounded)
    (fun p:AskJob=>query_fits p.query) narrow wide big
  have number:=NativeValueOracle.CNFPad.little
    (fun p:AskJob=>(query_fits p.query).trans_le (Nat.pow_le_pow_right (by decide) (width_mono p.bounded))) extended
  have product:=Words.arithmetic returned (fun p=>width p.total)
    (fun p=>(p.factor:ℤ)) (fun p=>(value p.query:ℤ)) .mul factor number
  apply NativeValueOracle.Capped.totalize
  apply ((constant returned [true]).computes.append product).congr
  intro p
  simp only [result,reply,Option.isSome_some,Option.getD_some,Words.operation,
    Int.cast_mul,Int.cast_natCast,Nat.cast_mul,List.cons_append,List.nil_append]

theorem total_size (p:AskJob):p.total≤p.raw.length:=by
  simp only [raw,List.length_cons,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem answer_size (p:AskJob):p.replyWord.length≤2*(p.raw.length+1)^2:=by
  have h:=p.bounded.trans p.total_size
  have sq:=Nat.mul_self_le_mul_self h
  simp only [replyWord,NativeBinary.encode_length,width]
  nlinarith

theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀p:AskJob,∀t W,
      FileCall.Returns D d (Fields.word (CoreQuery.raw p.query)) (Fields.word p.replyWord) t W→
      ∃u≤C*(p.raw.length+1)^e+t,
        FileCall.Returns Z o (Fields.word p.raw) (Fields.word p.result) u (C*(p.raw.length+1)^e+W):=by
  obtain ⟨Z,o,A,a,run_⟩:=callback before after D d
  have id_:PolyBound (fun n:ℕ=>n):=PolyBound.identity
  have c(k:ℕ):PolyBound (fun _:ℕ=>k):=PolyBound.constant k
  have fee:PolyBound (fun n=>A*(n+2*(n+1)^2+1)^a):=
    (c A).mul (((id_.add ((c 2).mul ((id_.add (c 1)).pow 2))).add (c 1)).pow a)
  obtain ⟨C,e,bound⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro p t W call
  obtain ⟨u,hu,ok⟩:=run_ p t W call
  have size:=p.answer_size
  have pay:A*(p.raw.length+p.replyWord.length+1)^a≤C*(p.raw.length+1)^e:=
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) a)).trans (bound p.raw.length)
  exact ⟨u,hu.trans (Nat.add_le_add_right pay t),space_mono ok (Nat.add_le_add_right pay W)⟩

end AskJob
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.AskJob.after
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.AskJob.ordinary
