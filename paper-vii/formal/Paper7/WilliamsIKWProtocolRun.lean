import Paper7.WilliamsIKWProtocolCase
import Paper7.WilliamsIKWTranscriptComparisonFiles

/-! A complete verifier input supplies the same purported response C1 and
the same chronological list of challenges to every local equation. -/
noncomputable section
namespace Paper7.WilliamsIKW.Deployment
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers SumCheck
structure Run {L:Language} (P:Plan L) where
  a : Case
  r : Challenges (Transcript.shell P.rounds) a.x.1 a.Q
namespace Run
variable {L:Language} {P:Plan L}
def R (u:Run P) := Case.horizon P u.a
def Q (u:Run P) := u.a.Q
def M (u:Run P) := Registers.M u.R u.Q
def H (u:Run P) := Registers.H u.R u.Q
def W (u:Run P) := Registers.W u.R u.Q
def e (u:Run P) := Grid.scaled u.R (Compact.expr (Case.J P u.a))
def a_ (u:Run P) := Responses.strategy (Case.code u.a) u.R u.M
def path (u:Run P) := Stages.points (List.ofFn u.r)
def tape (u:Run P) : Files.Word := Files.pair (CircuitLanguages.Fields.bits u.a.x) (Files.pair (tally u.Q)
    (Files.pair u.a.proof (challengeFile u.r)))
theorem path_length (u:Run P) : u.path.length=u.R := by simp [path,Stages.points,R,Case.horizon,Transcript.shell]
theorem path_bit (u:Run P) (i:Fin u.R) : u.path[i.val]?.getD 0=(u.r i).val := by
  have h : i.val < (Transcript.shell P.rounds).rounds.at_ u.a.x.1:=i.isLt
  simp [path,Stages.points,h]
theorem path_take (u:Run P) (i:Fin u.R) : u.path.take i.val=Transcript.previous (S:=Transcript.shell P.rounds) (n:=u.a.x.1) i u.r := by
  simp only [path,Stages.points,Transcript.previous,List.map_take]
theorem path_ok (u:Run P) : ∀z∈u.path,Precision.Fits z (Registers.coordinate u.R u.Q) := Registers.segment u.R u.Q (List.ofFn u.r) 
theorem case_ : Computes (tape (P:=P)) (Case.file∘a) := by
  have raw:=(copy (tape (P:=P))).computes
  exact raw.first.both (raw.second.first.both raw.second.second.first)
theorem challenge_ : Computes (tape (P:=P)) (fun u=>challengeFile u.r) := (copy _).computes.second.second.second
theorem r_ : N (tape (P:=P)) R := case_.then_ ((Case.horizon_file P).reindex a)
theorem q_ : N (tape (P:=P)) Q := case_.then_ (Case.q_file.reindex a)
theorem h_ : N (tape (P:=P)) H := Case.work_file r_ q_
theorem w_ : N (tape (P:=P)) W := plus h_ (const _ 2)
theorem format : Grid.Machine.Format (tape (P:=P)) W R := ⟨w_,r_,fun _=>Nat.succ_pos _, fun u=>Registers.grid_word u.R u.Q⟩
theorem response_ : Computes (tape (P:=P)) (Case.code∘a) := case_.then_ (Case.code_file.reindex a)
theorem wide_alphabet (u:Run P) : u.Q≤2^u.W := (Registers.challenge_room u.R u.Q (P.positive u.a.x.1)).trans
  (Nat.pow_le_pow_right Nat.zero_lt_two ((Registers.wide_room u.R u.Q).trans (Nat.le_add_right ..)))
theorem path_file : Computes (tape (P:=P)) (fun u=>Sample.bytes u.W u.path) :=
  Responses.challenge_bank (fun u:Run P=>u.r) (fun u=>u.a.positive) wide_alphabet q_ r_ w_
    (challenge_.congr (fun u=>(Transcript.row_bytes u.Q u.r).symm))

variable {α:Type} {s:α→Files.Word} (u:α→Run P)
theorem point_file (raw:Computes s (tape∘u)) (i:(x:α)→Fin (u x).R) (idx:N s (fun x=>(i x).val)) :
    Computes s (fun x=>Sample.bytes (u x).M ((u x).path.take (i x).val)) ∧ N s (fun x=>((u x).r (i x)).val) := by
  have rr:=raw.then_ (r_.reindex u)
  have qq:=raw.then_ (q_.reindex u)
  have parts:=Transcript.Comparison.full_signed (S:=Transcript.shell P.rounds) i (fun x=>(u x).r)
    (fun x=>(u x).a.positive) (fun x=>Registers.challenge_room _ _ (P.positive (u x).a.x.1))
    qq idx (plus (Case.height_file rr qq) (const s 2)) (raw.then_ (challenge_.reindex u))
  exact ⟨parts.1.congr (fun x=>congrArg (Sample.bytes (u x).M) ((u x).path_take (i x)).symm),parts.2⟩

def line_ (u:Run P) (i:Fin u.R) (z:ℤ) := Grid.value
  (Responses.answers (Case.code u.a) u.R u.M (u.R-(i.val+1)) (u.path.take i.val)) z
theorem line_file (raw:Computes s (tape∘u)) (i:(x:α)→Fin (u x).R) (idx:N s (fun x=>(i x).val))
    (z:α→ℤ) (point:Words.Out s (W∘u) z) : Words.Out s (W∘u) (fun x=>line_ (u x) (i x) (z x)) := by
  have rr:=raw.then_ (r_.reindex u)
  have qq:=raw.then_ (q_.reindex u)
  have ww:=raw.then_ (w_.reindex u)
  have F:Grid.Machine.Format s (W∘u) (R∘u):=⟨ww,rr,fun _=>Nat.succ_pos _,fun x=>Registers.grid_word (u x).R (u x).Q⟩
  have cells:=Responses.answers_file (raw.then_ (response_.reindex u)) rr (plus (Case.height_file rr qq) (const s 1))
    (minus rr (plus idx (const s 1))) ww (fun x=>Registers.short_room (u x).R (u x).Q) ((point_file u raw i idx).1)
  exact Grid.Machine.evaluated F _ z cells point
theorem line_fit (u:Run P) (i:Fin u.R) (z:ℤ) (ok:Precision.Fits z (Registers.coordinate u.R u.Q)) :
    Precision.Fits (line_ u i z) (Precision.evalBits u.R (Registers.coordinate u.R u.Q) u.M) := Registers.reply _ _ _ _ _ _ ok

end Run
end Paper7.WilliamsIKW.Deployment
#print axioms Paper7.WilliamsIKW.Deployment.Run.point_file
#print axioms Paper7.WilliamsIKW.Deployment.Run.line_file

