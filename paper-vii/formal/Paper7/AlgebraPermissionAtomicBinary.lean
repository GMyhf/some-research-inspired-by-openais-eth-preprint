import Paper7.AlgebraPermissionAtomicRecordBounds

/-! A uniform bit representation and executable decoder for the sparse
machine records, with a polynomial bound on all materialized bits. -/
namespace Paper7.AtomicBinary
open FinitePrecision AtomicProgram AtomicCode AtomicPrinting AtomicRecordBounds AtomicTableCode
variable {n p:ℕ} {w:Fin n→ℕ}
def tag:Act (Fin n)→ℕ
  | .input _=>0 | .literal _=>1 | .arithmetic .add=>2 | .arithmetic .sub=>3
  | .arithmetic .mul=>4 | .resize=>5 | .quotient _=>6 | .read _=>7
def argument:Act (Fin n)→ℕ
  | .input i=>i.val | .literal z=>z | .quotient k|.read k=>k | _=>0
def fields (r:Record (Fin n)):Fin 4→ℕ:=![tag r.act,r.phase,r.width,argument r.act]
def decode (v:Fin 4→ℕ):Option (Record (Fin n)):=match v 0 with
  | 0=>if h:v 3<n then some ⟨v 1,v 2,.input ⟨v 3,h⟩⟩ else none
  | 1=>some ⟨v 1,v 2,.literal (v 3)⟩
  | 2=>some ⟨v 1,v 2,.arithmetic .add⟩
  | 3=>some ⟨v 1,v 2,.arithmetic .sub⟩
  | 4=>some ⟨v 1,v 2,.arithmetic .mul⟩
  | 5=>some ⟨v 1,v 2,.resize⟩
  | 6=>some ⟨v 1,v 2,.quotient (v 3)⟩
  | 7=>some ⟨v 1,v 2,.read (v 3)⟩
  | _=>none

theorem exact_fields (r:Record (Fin n)):decode (fields r)=some r:=by
  obtain ⟨d,p,a⟩:=r
  cases a with
  | input i=>simp [fields,tag,decode,argument]
  | arithmetic op=>cases op <;> rfl
  | literal|resize|quotient|read=>rfl

def bits (F:ℕ) (r:Record (Fin n)):Fin 4→Fin F→Bool:=fun i t=>(fields r i).testBit t
def parse {F:ℕ} (data:Fin 4→Fin F→Bool):Option (Record (Fin n)):=decode (fun i=>(WordSimulation.bitWord (data i)).toNat)
def width (n M P:ℕ):ℕ:=P+M+n+8

theorem fits {M P:ℕ} {r:Record (Fin n)} (valid:Bounded M P r) (j:Fin 4):
    fields r j<2^width n M P:=by
  let F:=width n M P
  have base:P≤F:=by dsimp [F,width];omega
  have power:2^P≤2^F:=Nat.pow_le_pow_right (by decide) base
  have bound:F<2^F:=Nat.lt_two_pow_self
  have capM:=valid.1
  have capP:=valid.2.1
  obtain ⟨d,p,a⟩:=r
  dsimp only at capM capP
  have tg:tag a≤7:=by cases a with
                       | arithmetic op=>cases op <;> norm_num [tag]
                       | _=>norm_num [tag]
  have args:argument a<2^F:=by
    have ha:=valid.2.2
    cases a with
    | input i=>dsimp [argument];apply lt_of_le_of_lt _ bound;dsimp [F,width];omega
    | literal z=>exact (show z<2^P from ha).trans_le power
    | quotient k|read k=>exact ((show k≤P from ha).trans base).trans_lt bound
    | arithmetic|resize=>exact Nat.two_pow_pos _
  change _<2^F
  fin_cases j
  · apply lt_of_le_of_lt _ bound
    change tag a≤F;dsimp [F,width];omega
  · apply lt_of_le_of_lt _ bound
    change d≤F;dsimp [F,width];omega
  · exact (capP.trans base).trans_lt bound
  · exact args

theorem roundtrip {M P:ℕ} {r:Record (Fin n)} (valid:Bounded M P r):
    parse (bits (width n M P) r)=some r:=by
  let F:=width n M P
  have at_ (i:Fin 4):(WordSimulation.bitWord (bits F r i)).toNat=fields r i:=by
    let v:=BitVec.ofNatLT (fields r i) (fits valid i)
    have e:bits F r i=WordSimulation.bits v:=by
      funext t;change (fields r i).testBit t=(BitVec.ofNatLT _ _).getLsbD t;rw [BitVec.getLsbD_ofNatLT]
    rw [e,WordSimulation.bitWord_bits];rfl
  exact (congrArg decode (funext at_)).trans (exact_fields r)

theorem parse_all {M P:ℕ} (rs:List (Record (Fin n))) (ok:∀r∈rs,Bounded M P r):
    (rs.map (bits (width n M P))).mapM parse=some rs:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have head:=roundtrip (ok r (by simp))
    have tail:=ih (fun q hq=>ok q (by simp [hq]))
    rw [List.map_cons,List.mapM_cons,head,tail];rfl

def file (c:ℕ) (L:List ℕ) (hp:0<p) (W:ℕ) (l:List (Row w p)):List (Fin 4→Fin (width n L.length (p+W))→Bool):=
  (emit (program c L hp l) []).map (bits _)

theorem original (c:ℕ) (L:List ℕ) (hp:0<p) (W:ℕ) (l:List (Row w p))
    (legal:∀r∈l,admissible L.sum c r) (bound:∀r∈l,∀b∈r.1,w b.1≤W):
    (file c L hp W l).mapM parse=some (emit (program c L hp l) []) ∧
    (file c L hp W l).length*(4*width n L.length (p+W))≤
      (3*positions l*(L.length+12)+13*l.length+1)*(4*width n L.length (p+W)):=by
  obtain ⟨_,cost,wp⟩:=AtomicPrinting.original l c L hp W legal bound
  have ok:=records (program c L hp l) _ _ le_rfl wp [] (by simp)
  constructor
  · exact parse_all _ ok
  · simpa only [file,List.length_map] using Nat.mul_le_mul_right (4*width n L.length (p+W)) cost

#print axioms roundtrip
#print axioms original
end Paper7.AtomicBinary
