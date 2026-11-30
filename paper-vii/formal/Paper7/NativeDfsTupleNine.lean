import Paper7.NativeDfsParameterTuple
namespace Paper7.NativeDfsControl.Files

theorem tupleNine {α:Type u} (s:α→Word) (x0 x1 x2 x3 x4 x5 x6 x7 x8:α→ℕ)
    (h0:Prints s (fun a=>tally (x0 a)))
    (h1:Prints s (fun a=>tally (x1 a)))
    (h2:Prints s (fun a=>tally (x2 a)))
    (h3:Prints s (fun a=>tally (x3 a)))
    (h4:Prints s (fun a=>tally (x4 a)))
    (h5:Prints s (fun a=>tally (x5 a)))
    (h6:Prints s (fun a=>tally (x6 a)))
    (h7:Prints s (fun a=>tally (x7 a)))
    (h8:Prints s (fun a=>tally (x8 a))):
    Prints s (fun a=>tuple (![x0 a,x1 a,x2 a,x3 a,x4 a,x5 a,x6 a,x7 a,x8 a]:Fin 9→ℕ)):=by
  apply tuple_written s (fun a=>![x0 a,x1 a,x2 a,x3 a,x4 a,x5 a,x6 a,x7 a,x8 a]);intro j;fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.tupleNine
