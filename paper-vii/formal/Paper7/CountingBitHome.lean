import Paper7.CountingBitUniform
import Paper7.OracleOutputHome

/-! Full ordinary and relative counts return on an actually rewound
standard file port, ready for the next physical computation. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits
open ReductionLanguages Counter

def file (f : Input→ℕ) (m : ℕ) (x : Input):Input:=
  Fields.word (CircuitEncoding.Code.field ((x.1+2)^m+1) (f x))
def device (m : ℕ):=OutputHome.machine (Driver.machine m) (Fin.last (Streams.T 13))

theorem returned (f : Input→ℕ) (m : ℕ) (fits : ∀x : Input,f x<2^((x.1+2)^m+1)):
    ∃C e : ℕ,OutputHome.PrintsWithin (device m) (Fin.last (Streams.T 13)) (oracle f)
      (file f m) (fun n=>C*(n+1)^e):=by
  obtain ⟨A,d,emitted⟩:=uniform f m fits
  have emits : ∀x : Input,∃t≤A*(x.1+1)^d,
      let S:=(Driver.machine m).execute (oracle f) 0 ((Driver.machine m).initial x) t
      (Driver.machine m).command S=.halt ∧
      S.head (Fin.last (Streams.T 13))=(CircuitEncoding.Code.field ((x.1+2)^m+1) (f x)).length ∧
      ∀z b,S.tape (Fin.last (Streams.T 13)) z b=
        RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field ((x.1+2)^m+1) (f x))) z b:=by
    intro x;simpa only [CircuitEncoding.Code.field_length] using emitted x
  have home:=OutputHome.converts (Driver.machine m) (Fin.last (Streams.T 13)) (oracle f)
    (fun x=>CircuitEncoding.Code.field ((x.1+2)^m+1) (f x)) (fun n=>A*(n+1)^d) (fun n=>(n+2)^m+1)
    emits (by intro x;rw [CircuitEncoding.Code.field_length])
  have poly : PolyBound (fun n=>A*(n+1)^d+((n+2)^m+1)+3):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,bound⟩:=poly
  refine ⟨C,e,?_⟩;intro x
  obtain ⟨t,ht,halt,zero,bytes⟩:=home x
  exact ⟨t,ht.trans (bound x.1),halt,zero,bytes⟩

theorem ordinary_file (f : Input→ℕ) (sharp : SharpP f):
    ∃m C e : ℕ,OutputHome.PrintsWithin (device m) (Fin.last (Streams.T 13)) (oracle f)
      (file f m) (fun n=>C*(n+1)^e):=by
  obtain ⟨m,fit⟩:=sharp_bound f sharp
  obtain ⟨C,e,works⟩:=returned f m fit
  exact ⟨m,C,e,works⟩

theorem relative_file (A : Word→Bool) (f : Input→ℕ) (sharp : Complexity.SharpP A f):
    ∃m C e : ℕ,OutputHome.PrintsWithin (device m) (Fin.last (Streams.T 13)) (oracle f)
      (file f m) (fun n=>C*(n+1)^e):=by
  obtain ⟨m,fit⟩:=relative_bound A f sharp
  obtain ⟨C,e,works⟩:=returned f m fit
  exact ⟨m,C,e,works⟩

#print axioms ordinary_file
#print axioms relative_file
end Paper7.CircuitLanguages.Relativized.CountBits
