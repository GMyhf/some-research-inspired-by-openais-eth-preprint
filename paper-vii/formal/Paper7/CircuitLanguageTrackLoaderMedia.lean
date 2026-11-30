import Paper7.CircuitLanguageTrackPairs
import Paper7.NativeFamilySeed
import Paper7.CircuitLanguageFields

/-! The initial binary word is consumed in place. Its occupied marker
becomes a unary length on track seven, and its data bits are copied to
the family's ordinary memory. Track two temporarily marks the origin. -/
namespace Paper7.CircuitLanguages.Preparation.TrackLoad
open WordSimulation WordSimulation.MultiTape ReductionLanguages

abbrev Letter:=Fin 8→Bool
def valbit (x : Input) (z : ℤ) : Bool:=
  if h:0≤z ∧ z.toNat<x.1 then x.2 ⟨z.toNat,h.2⟩ else false
def source (x : Input) (j : ℕ) (mark : Bool) (z : ℤ) (h : Fin 8) : Bool:=
  if h=2 then mark && decide (z=0) else if 0≤z ∧ z<(j:ℤ) then decide (h=7)
  else if h=0 then valbit x z else decide (h=1 ∧ 0≤z ∧ z.toNat<x.1)
def buffer (x : Input) (j : ℕ) (z : ℤ) (h : Fin 8) : Bool:=
  decide (h=0 ∧ 0≤z ∧ z<(j:ℤ)) && valbit x z
def orig (x : Input) (z : ℤ) (h : Fin 8) :=
  if h=0 then valbit x z else decide (h=1 ∧ 0≤z ∧ z.toNat<x.1)
theorem start_source (x : Input) (z : ℤ) (h : Fin 8) : source x 0 false z h=orig x z h:=by
  by_cases m:h=2
  · subst h;simp [source,orig]
  · simp [source,m,orig]
theorem empty_buffer (x : Input) (z : ℤ) (h : Fin 8) : buffer x 0 z h=false:=by simp [buffer]
theorem clean_source (x : Input) (z : ℤ) (h : Fin 8) :
    source x x.1 false z h=(if h=Fin.last 7 then UnaryLoader.bit x.1 z else false):=by
  have cmp : (0≤z ∧ z<(x.1:ℤ)) ↔ (0≤z ∧ z.toNat<x.1):=by omega
  by_cases hit:0≤z ∧ z<(x.1:ℤ)
  · fin_cases h <;> simp [source,hit,UnaryLoader.bit]
  · simp only [source,if_neg hit,UnaryLoader.bit,decide_eq_false hit,valbit]
    have out_ : ¬(0≤z ∧ z.toNat<x.1):=mt cmp.mpr hit
    fin_cases h <;> simp [out_]
theorem full_buffer (x : Input) (z : ℤ) (h : Fin 8) :
    buffer x x.1 z h=(if h=0 then valbit x z else false):=by
  by_cases a:h=0 <;> by_cases b:0≤z ∧ z<(x.1:ℤ)
  · simp [buffer,a,b]
  · have out_ : ¬(0≤z ∧ z.toNat<x.1):=by omega
    simp [buffer,a,b,valbit,out_]
  · simp [buffer,a]
  · simp [buffer,a]

theorem list_value (x : Input) (z : ℤ) : valbit x z=Streaming.sym false (Fields.bits x) z:=by
  by_cases low:z<0
  · simp [valbit,Streaming.sym,low,show ¬0≤z by omega]
  · have pos : 0≤z:=by omega
    by_cases h:z.toNat<x.1
    · simp [valbit,Streaming.sym,Fields.bits,low,pos,h]
    · simp [valbit,Streaming.sym,Fields.bits,low,pos,h]

def flag (old : Letter) (b : Bool) (h : Fin 8):=if h=2 then b else old h
theorem toggle (x : Input) (j : ℕ) (a b : Bool) (z : ℤ) (h : Fin 8) :
    (if z=0 then flag (source x j a 0) b h else source x j a z h)=source x j b z h:=by
  by_cases track:h=2 <;> by_cases pos:z=0 <;> simp [source,flag,track,pos]
def unaryWord (old : Letter) (h : Fin 8):=if h=2 then old h else decide (h=7)
def bitWord (b : Bool) (h : Fin 8):=decide (h=0) && b

theorem write_source (x : Input) (j : ℕ) (z : ℤ) (h : Fin 8) :
    (if z=(j:ℤ) then unaryWord (source x j true j) h else source x j true z h)=source x (j+1) true z h:=by
  by_cases pos:z=(j:ℤ)
  · subst z;by_cases track:h=2 <;> simp [source,unaryWord,track]
  · have same : (0≤z ∧ z<((j+1:ℕ):ℤ)) ↔ (0≤z ∧ z<(j:ℤ)):=by omega
    simp only [if_neg pos,source,same]
theorem write_buffer (x : Input) (j : ℕ) (z : ℤ) (h : Fin 8) :
    (if z=(j:ℤ) then bitWord (valbit x j) h else buffer x j z h)=buffer x (j+1) z h:=by
  by_cases pos:z=(j:ℤ)
  · subst z;simp [bitWord,buffer]
  · have same : (h=0 ∧ 0≤z ∧ z<((j+1:ℕ):ℤ)) ↔ (h=0 ∧ 0≤z ∧ z<(j:ℤ)):=by omega
    simp only [if_neg pos,buffer,same]

theorem at_data (x : Input) (j : ℕ) : source x j true j 0=valbit x j:=by simp [source]
theorem at_presence (x : Input) (j : ℕ) : source x j true j 1=decide (j<x.1):=by simp [source]
theorem at_origin (x : Input) (n j : ℕ) : source x n true j 2=decide (j=0):=by simp [source]

end Paper7.CircuitLanguages.Preparation.TrackLoad
#print axioms Paper7.CircuitLanguages.Preparation.TrackLoad.clean_source
#print axioms Paper7.CircuitLanguages.Preparation.TrackLoad.write_buffer

