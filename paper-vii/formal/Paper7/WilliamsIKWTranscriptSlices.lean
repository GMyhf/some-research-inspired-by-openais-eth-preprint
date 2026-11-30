import Paper7.WilliamsIKWTranscriptFields
import Paper7.WilliamsIKWTranscriptAuxiliary

/-! Actual parse points for both the verifier's full challenge tape and
the root comparison's shorter transcript. The preceding word and new
value have independent physical projections from the same byte stream. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages
open MainUniform MainUniform.Numbers

def before {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (j:Fin i.val):Fin Q:=
  r ⟨j.val,j.isLt.trans i.isLt⟩

theorem first_values {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):
    (List.ofFn r).take i.val=List.ofFn (before i r):=by
  apply List.ext_getElem (by simp)
  intro k hk hi
  simp [before]

theorem before_bytes {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):
    prior i r=bytes Q (List.ofFn (before i r)):=by rw [prior_bytes,first_values]

theorem before_values {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):
    ((List.ofFn (before i r)).map (fun z=>(z.val:ℤ)))=previous i r:=by rw [previous,first_values]

theorem prior_length {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):
    (prior i r).length=i.val*bits Q:=by
  have h:=history_length i r (r i)
  simp only [history,List.length_append,Code.field_length,span,Nat.add_mul,Nat.one_mul] at h
  omega

theorem before_cut {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q):
    (history i r z).take (i.val*bits Q)=prior i r:=List.take_left' (prior_length i r)

theorem full_parts {α:Type} {s:α→Word} {S:Shape} {n Q:α→ℕ} (i:(x:α)→Fin (S.rounds.at_ (n x)))
    (r:(x:α)→Challenges S (n x) (Q x))
    (pos:∀x,0<Q x) (q:N s Q) (idx:N s (fun x=>(i x).val))
    (all_:Computes s (fun x=>challengeFile (r x))):
    Computes s (fun x=>bytes (Q x) (List.ofFn (before (i x) (r x)))) ∧ N s (fun x=>(r x (i x)).val):=by
  have cut:=(WilliamsLex.split_file (mul idx (FieldTape.binary_width pos q)) all_).first
  exact ⟨cut.congr (fun x=>(prior_take (i x) (r x)).trans (before_bytes (i x) (r x))),
    read_row r i pos q idx (all_.congr (fun x=>(row_bytes (Q x) (r x)).symm))⟩

theorem short_parts {α:Type} {s:α→Word} {S:Shape} {n Q:α→ℕ} (i:(x:α)→Fin (S.rounds.at_ (n x)))
    (r:(x:α)→Challenges S (n x) (Q x)) (z:(x:α)→Fin (Q x))
    (pos:∀x,0<Q x) (q:N s Q) (idx:N s (fun x=>(i x).val))
    (all_:Computes s (fun x=>history (i x) (r x) (z x))):
    Computes s (fun x=>bytes (Q x) (List.ofFn (before (i x) (r x)))) ∧ N s (fun x=>(z x).val):=by
  have cut:=(WilliamsLex.split_file (mul idx (FieldTape.binary_width pos q)) all_).first
  have last_:=read_history i r z (fun x=>Fin.last (i x).val) pos q idx all_
  exact ⟨cut.congr (fun x=>(before_cut (i x) (r x) (z x)).trans (before_bytes (i x) (r x))),
    last_.congr (fun x=>by simp [value])⟩

theorem previous_parts {α:Type} {s:α→Word} {S:Shape} {n Q:α→ℕ} (i:(x:α)→Fin (S.rounds.at_ (n x)))
    (r:(x:α)→Challenges S (n x) (Q x)) (old:∀x,0<(i x).val)
    (pos:∀x,0<Q x) (q:N s Q) (idx:N s (fun x=>(i x).val))
    (all_:Computes s (fun x=>challengeFile (r x))):
    let j:=fun x=> (⟨(i x).val-1,(Nat.sub_le ..).trans_lt (i x).isLt⟩:Fin (S.rounds.at_ (n x)))
    Computes s (fun x=>bytes (Q x) (List.ofFn (before (j x) (r x)))) ∧ N s (fun x=>(r x (j x)).val) ∧
      ∀x,(j x).val+1=(i x).val:=by
  dsimp only
  let j:=fun x=> (⟨(i x).val-1,(Nat.sub_le ..).trans_lt (i x).isLt⟩:Fin (S.rounds.at_ (n x)))
  have parts:=full_parts j r pos q (minus idx (const s 1)) all_
  exact ⟨parts.1,parts.2,fun x=>Nat.sub_add_cancel (old x)⟩

def shell (rs:Polynomial):Shape:=⟨rs,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

structure Request (rs:Polynomial) where
  x:Input
  Q:ℕ
  positive:0<Q
  m:Word
  T:Word
  round:Fin (rs.at_ x.1)
  challenges:Challenges (shell rs) x.1 Q
  z:Fin Q
namespace Request
def history_ (c:Request rs):Word:=history c.round c.challenges c.z
def source (c:Request rs):Word:=with_aux c.T c.x c.Q c.m c.round.val c.history_
def of_fields {S:Shape} (x:Input) (Q:ℕ) (pos:0<Q) (m:ProofBytes S x.1 Q) (T:Word)
    (i:Fin (S.rounds.at_ x.1)) (r:Challenges S x.1 Q) (z:Fin Q):Request S.rounds:=
  ⟨x,Q,pos,List.ofFn m,T,i,r,z⟩
theorem spelled {S:Shape} (x:Input) (Q:ℕ) (pos:0<Q) (m:ProofBytes S x.1 Q) (T:Word)
    (i:Fin (S.rounds.at_ x.1)) (r:Challenges S x.1 Q) (z:Fin Q):
    (of_fields x Q pos m T i r z).source=with_aux T x Q (List.ofFn m) i.val (history i r z):=rfl
theorem projections:Computes (source (rs:=rs)) T ∧ Computes (source (rs:=rs)) (fun c=>Fields.bits c.x) ∧
    N (source (rs:=rs)) Q ∧ Computes (source (rs:=rs)) m ∧
    N (source (rs:=rs)) (fun c=>c.round.val) ∧ Computes (source (rs:=rs)) history_:=by
  let src:=source (rs:=rs)
  have all_:Computes src src:=(copy src).computes
  exact ⟨all_.first,all_.second.first,all_.second.second.first,all_.second.second.second.first,
    all_.second.second.second.second.first,all_.second.second.second.second.second⟩
theorem n_file:N (source (rs:=rs)) (fun c=>c.x.1):=((NativeValueOracle.Capped.totalize projections.2.1).length_.computes).congr
  (fun c=>congrArg tally (List.length_ofFn (f:=c.x.2)))
theorem rounds_file:N (source (rs:=rs)) (fun c=>rs.at_ c.x.1):=mul (const _ rs.coefficient) (timesPower rs.degree (plus n_file (const _ 1)))
end Request

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.full_parts
#print axioms Paper7.WilliamsIKW.Transcript.short_parts
#print axioms Paper7.WilliamsIKW.Transcript.previous_parts
#print axioms Paper7.WilliamsIKW.Transcript.Request.projections
