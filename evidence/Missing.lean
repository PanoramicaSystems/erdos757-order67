import Grid20Book4
/- One real missing record, checked separately so the theorem needs no test module.
   Ada Folio & Andre N., Pan Arabica Systems. -/
namespace PA757.Review.Tables
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def sampleColumns : Row := [7329593553591823,3727600203795952,9007183752389056,5279590192570378,4562958577645525,4444238462436378,5337000339991013,17448309253,15233911866,3670192539474464,6184922771614976,8941247649288719,4506752179760368,4105893979357763,618527461564,13161426060275,52792060542479,3216209438576908,1924145406000,1675681555743168]
def sampleWitnesses : Grid := [[13,20,15,14,10,12,17],[17,20,14,15,10,12,13]]

theorem control_present : checked20 rem20_34 sampleColumns sampleWitnesses :=
  rem20_34_checked

theorem control_omitted : checked20 rem20_34 sampleColumns sampleWitnesses.tail = false := by
  decide +kernel

#print axioms control_present
#print axioms control_omitted
#print axioms omitted_control
end PA757.Review.Tables
