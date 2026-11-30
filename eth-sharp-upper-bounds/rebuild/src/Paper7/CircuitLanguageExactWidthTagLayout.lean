import Paper7.CircuitLanguageExactWidthTagRecords

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Relativized WitnessFields

def slice (p n : Term k):Field k:=⟨n,fun j=>.bit (p.plus j)⟩
theorem slice_value (p n : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (a : ℕ) (r : Word)
    (sp:p.eval v=a) (no:n.eval v=r.length) (read_:∀i,∀hi:i<r.length,m (a+i:ℕ)=r[i]):
    Fits (slice p n) v m r:=by
  refine ⟨no,?_⟩;intro i h;change m (p.eval v+i.eval v:ℕ)=_;rw [sp];exact read_ _ h

def lead (b : Term k):=(b.times (.constant 3)).plus (.constant 1)
def width_ (b : Term k):=(Term.constant 6).plus (b.times (.constant 2))
def pitch (flag : Bool) (b : Term k):=(Term.constant flag.toNat).plus (width_ b)
def place (flag : Bool) (b i : Term k):=((lead b).plus (i.times (pitch flag b))).plus (.constant flag.toNat)
def nextRow (tag : Bool) (b i : Term k):Field k:=
  let field_:=slice (place tag b i) (width_ b)
  if tag then field_ else append (lit [false]) field_
def plan (tag : Bool) (n b g : Term k):WitnessRows.Plan k:=
  WitnessRows.append (WitnessRows.one (slice (.constant 0) (lead b)))
    (WitnessRows.append (WitnessRows.many g (nextRow tag b)) (WitnessRows.one (slice (n.minus b) b)))
def pieces (tag : Bool) (pre : Word) (rows_ : List Word) (tail : Word):List Word:=
  [pre]++(rows_.map (decorate (!tag))++[tail])
theorem pieces_flat (tag : Bool) (pre : Word) (rows_ : List Word) (tail : Word):
    (pieces tag pre rows_ tail).flatten=text (!tag) pre rows_ tail:=by
  simp only [pieces,text,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,←List.flatMap_def,List.append_assoc]

theorem layout_fit (tag : Bool) (n b g : Term k) (v : Fin k→ℕ) (pre tail : Word) (xs : List Word)
    (N:n.eval v=(text tag pre xs tail).length) (B:b.eval v=tail.length) (G:g.eval v=xs.length)
    (preLen:pre.length=3*tail.length+1) (rowLen:∀r∈xs,r.length=6+2*tail.length):
    WitnessRows.Fits (plan tag n b g) v (Streaming.sym false (text tag pre xs tail)) (pieces tag pre xs tail):=by
  let m:=Streaming.sym false (text tag pre xs tail)
  have heading:(lead b).eval v=pre.length:=by
    simp only [lead,Term.plus,Term.eval,Bin.eval,Term.times_value,B,preLen];omega
  have hcopy:Fits (slice (.constant 0) (lead b)) v m pre:=by
    apply slice_value _ _ _ _ 0 _ rfl heading
    intro j hj
    simpa only [m,text,List.nil_append,List.length_nil,List.append_assoc] using physical_bit [] pre (xs.flatMap (decorate tag)++tail) j hj
  have final_:Fits (slice (n.minus b) b) v m tail:=by
    have a:(n.minus b).eval v=(pre++xs.flatMap (decorate tag)).length:=by
      change n.eval v-b.eval v=_;rw [N,B];simp only [text,List.length_append];omega
    apply slice_value _ _ _ _ _ _ a B
    intro j hj
    simpa only [m,text,List.append_nil] using physical_bit (pre++xs.flatMap (decorate tag)) tail [] j hj
  have allRows:WitnessRows.Fits (WitnessRows.many g (nextRow tag b)) v m (xs.map (decorate (!tag))):=by
    refine ⟨by simpa only [WitnessRows.many,List.length_map] using G,?_⟩
    intro i j hi
    have is_:i.eval v<xs.length:=by simpa only [List.length_map] using hi
    let r:=xs[i.eval v]
    have len:r.length=6+2*tail.length:=rowLen r (List.getElem_mem is_)
    have at_:(place tag b i).eval v=pre.length+i.eval v*(tag.toNat+(6+2*tail.length))+tag.toNat:=by
      simp only [place,Term.plus,Term.eval,Bin.eval,Term.times_value,heading,pitch,width_,B];ring
    have rc:Fits (slice (place tag b i) (width_ b)) v m r:=by
      apply slice_value _ _ _ _ _ _ at_ (by simp only [width_,Term.plus,Term.eval,Bin.eval,Term.times_value,B,len];omega)
      intro l hl
      exact row_digit (6+2*tail.length) tag pre tail xs (i.eval v) l rowLen is_ (len ▸ hl)
    have fo:Fits (nextRow tag b i) v m (decorate (!tag) r):=by
      cases tag with
      | true=>exact rc
      | false=>exact appended (literal [false] v m) rc
    change (WitnessRows.slot (nextRow tag b i) j).see v m=_
    rw [List.getElem_map]
    exact WitnessRows.slot_value _ _ _ _ fo j
  exact WitnessRows.appended (WitnessRows.single _ _ _ _ hcopy)
    (WitnessRows.appended allRows (WitnessRows.single _ _ _ _ final_))

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.layout_fit
